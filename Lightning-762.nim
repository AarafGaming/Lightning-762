import std/[algorithm, atomics, os, strutils, times, options, hashes]
import nimchess/[uciserver, movegen, position, types]
import nnue_eval

const
  MateScore = 30000
  InfinityScore = 32000
  MaxQDepth = 10
  MaxPly = 128
  TTSize = 1 shl 17
  HistorySize = 8192
  MaxAdaptiveDepth = 28
  WinningEnableScore = 900      # +9.00 pawns, from the engine's perspective
  WinningKeepScore = 650        # Leave conversion mode if the edge falls below +6.50
  WinningMinDepth = 4
  EstimatedEngineElo = 2200 # Provisional; calibrate with rated match testing.
  MinLimitElo = 800
  MaxLimitElo = 3000
  PieceValue: array[Piece, int] = [100, 320, 335, 500, 950, 20000, 0]


type
  BoundType = enum
    btExact, btLower, btUpper

  TTEntry = object
    key: Hash
    depth: int
    score: int
    bound: BoundType
    bestMove: Move
    valid: bool

  MyEngine = ref object of EngineBase
    moveCount: int
    tt: seq[TTEntry]
    history: array[HistorySize, int]
    winningMode: bool
    winningStreak: int
    limitStrength: bool
    limitElo: int

  SearchResult = object
    score: int
    line: seq[Move]
    aborted: bool

  RootMoveScore = object
    move: Move
    score: int
    line: seq[Move]

  SearchContext = object
    nodes: int
    stopFlag: ptr Atomic[bool]
    deadline: float
    nodeLimit: int
    stopped: bool
    path: seq[Position]
    tt: seq[TTEntry]
    killers: array[MaxPly, array[2, Move]]
    history: array[HistorySize, int]
    winningMode: bool


proc nextRandom(state: var uint64): uint64 {.inline.} =
  # xorshift64*: local to one onGo call; no global RNG state or lock needed.
  state = state xor (state shr 12)
  state = state xor (state shl 25)
  state = state xor (state shr 27)
  result = state * 2685821657736338717'u64

proc shouldStop(ctx: var SearchContext): bool =
  inc ctx.nodes
  if ctx.stopped:
    return true

  # Node limits remain exact. Poll external stop and wall-clock deadlines
  # together every 64 nodes to avoid an atomic load on every search node.
  if ctx.nodeLimit < int.high and ctx.nodes >= ctx.nodeLimit:
    ctx.stopped = true
  elif (ctx.nodes and 63) == 0:
    if ctx.stopFlag != nil and ctx.stopFlag[].load:
      ctx.stopped = true
    elif ctx.deadline > 0.0 and epochTime() >= ctx.deadline:
      ctx.stopped = true

  ctx.stopped

proc repetitionCount(position: Position, path: seq[Position]): int =
  # Every ply flips the side to move, so only every second stored position
  # can match this node. The current node is the last element of ctx.path.
  var i = path.len - 1
  while i >= 0:
    if path[i] ~ position:
      inc result
      if result >= 3:
        return result
    i -= 2

proc positionKey(position: Position): Hash =
  # nimchess exposes the board bitboards, side to move, castling rook sources,
  # and en-passant target. Combine all repetition-relevant state.
  result = hash(position.pieces)
  result = result !& hash(position.colors)
  result = result !& hash(position.rookSource)
  result = result !& hash(position.us)
  result = result !& hash(position.enPassantTarget)
  result = !$result

proc ttIndex(key: Hash, size: int): int {.inline.} =
  int(cast[uint64](key) and uint64(size - 1))

proc scoreToTT(score, ply: int): int {.inline.} =
  if score > MateScore - MaxPly:
    score + ply
  elif score < -MateScore + MaxPly:
    score - ply
  else:
    score

proc scoreFromTT(score, ply: int): int {.inline.} =
  if score > MateScore - MaxPly:
    score - ply
  elif score < -MateScore + MaxPly:
    score + ply
  else:
    score

proc probeTT(ctx: var SearchContext, key: Hash): TTEntry {.inline.} =
  let entry = ctx.tt[ttIndex(key, ctx.tt.len)]
  if entry.valid and entry.key == key:
    return entry
  TTEntry(valid: false)

proc storeTT(ctx: var SearchContext, key: Hash, depth, score, ply: int,
             bound: BoundType, bestMove: Move) =
  let index = ttIndex(key, ctx.tt.len)
  let old = ctx.tt[index]
  # Prefer deeper results, but always replace collisions and stale shallow data.
  if not old.valid or old.key != key or depth >= old.depth or bound == btExact:
    ctx.tt[index] = TTEntry(
      key: key,
      depth: depth,
      score: scoreToTT(score, ply),
      bound: bound,
      bestMove: bestMove,
      valid: true
    )

proc historyIndex(move: Move): int {.inline.} =
  int(cast[uint64](hash(move)) and uint64(HistorySize - 1))

proc moveOrderScore(position: Position, move: Move,
                    preferred: Move, ctx: ptr SearchContext = nil,
                    ply: int = 0): int {.inline.} =
  if not preferred.isNoMove and move == preferred:
    return 1_000_000

  if move.promoted != noPiece:
    result += 80_000 + PieceValue[move.promoted]

  if move.isCapture:
    let victim = move.captured(position)
    let attacker = move.moved(position)
    result += 50_000 + PieceValue[victim] * 10 - PieceValue[attacker]
  elif ctx != nil:
    if ply < MaxPly:
      if move == ctx[].killers[ply][0]:
        result += 15_000
      elif move == ctx[].killers[ply][1]:
        result += 14_000
    result += min(10_000, ctx[].history[historyIndex(move)])

  # Deliberately do not build a child position just to detect checks here.
  # The search computes check status when it actually explores the move.

proc orderedMoves(position: Position, moves: seq[Move],
                  preferred: Move, ctx: ptr SearchContext = nil,
                  ply: int = 0): seq[Move] =
  if moves.len <= 1:
    return moves

  # Compute each move's score exactly once. Calling moveOrderScore inside the
  # sort comparator repeatedly made doMove() and inCheck() run many times per
  # move, because sorting compares the same moves repeatedly.
  var scored = newSeqOfCap[tuple[move: Move, score: int]](moves.len)
  for move in moves:
    scored.add((move: move,
                score: moveOrderScore(position, move, preferred, ctx, ply)))

  scored.sort(proc(a, b: tuple[move: Move, score: int]): int =
    cmp(b.score, a.score))

  result = newSeqOfCap[Move](scored.len)
  for item in scored:
    result.add(item.move)

proc recordQuietCutoff(ctx: var SearchContext, move: Move,
                       ply, depth: int) =
  if move.isCapture or move.promoted != noPiece:
    return

  if ply < MaxPly:
    if move != ctx.killers[ply][0]:
      ctx.killers[ply][1] = ctx.killers[ply][0]
      ctx.killers[ply][0] = move

  let idx = historyIndex(move)
  ctx.history[idx] = min(100_000, ctx.history[idx] + depth * depth)

proc countTacticalMoves(moves: seq[Move]): int =
  for move in moves:
    if move.isTactical:
      inc result

proc adaptiveBranchFactor(moves: seq[Move], depth: int,
                          inCheck: bool): int {.inline.} =
  let legalCount = moves.len
  result =
    if legalCount < 12: 7
    elif legalCount < 25: 8
    else: 9

  if depth <= 2:
    inc result

  # This is a reduction threshold, not a hard move limit: every legal move
  # is still searched, and check evasions are never reduced by this policy.
  if inCheck:
    result = moves.len
  else:
    result = min(10, max(6, result))

proc quiescence(position: Position, alpha, beta, ply, qDepth: int,
                ctx: var SearchContext): SearchResult =
  if ctx.shouldStop():
    # The caller discards scores from aborted subtrees, so another NNUE pass
    # here only wastes time while the search unwinds.
    return SearchResult(score: 0, aborted: true)

  # Do not let long checking sequences recurse beyond the fixed search stack.
  # At the hard ply limit, still recognize mate/stalemate before falling back
  # to the evaluator.
  if ply >= MaxPly - 1:
    let atLimitCheck = position.inCheck(position.us)
    let atLimitMoves = position.legalMoves
    if atLimitMoves.len == 0:
      if atLimitCheck:
        return SearchResult(score: -MateScore + ply)
      return SearchResult(score: 0)
    return SearchResult(score: evaluateNNUE(position))

  let inCheck = position.inCheck(position.us)
  let legalMoves = position.legalMoves

  if legalMoves.len == 0:
    if inCheck:
      return SearchResult(score: -MateScore + ply)
    return SearchResult(score: 0)

  if repetitionCount(position, ctx.path) >= 3:
    return SearchResult(score: 0)

  var currentAlpha = alpha
  if not inCheck:
    let standPat = evaluateNNUE(position)
    if standPat >= beta:
      return SearchResult(score: standPat)
    currentAlpha = max(currentAlpha, standPat)
    if qDepth >= MaxQDepth:
      return SearchResult(score: standPat)

  # A checked side must search evasions; never stand pat in check.
  # At the q-depth cap, a checked node is still searched for one ply, then
  # any resulting non-check position may use the normal cap.
  var tactical: seq[Move]
  if inCheck:
    tactical = legalMoves
  else:
    tactical = newSeqOfCap[Move](legalMoves.len)
    for move in legalMoves:
      if move.isTactical:
        tactical.add(move)

  for move in orderedMoves(position, tactical, noMove, addr ctx, ply):
    let childPosition = position.doMove(move)
    ctx.path.add(childPosition)
    let child = quiescence(childPosition, -beta, -currentAlpha,
                           ply + 1, qDepth + 1, ctx)
    discard ctx.path.pop()

    if child.aborted:
      return SearchResult(score: 0, aborted: true)

    let score = -child.score
    if score >= beta:
      return SearchResult(score: score)
    currentAlpha = max(currentAlpha, score)

  SearchResult(score: currentAlpha)

proc search(position: Position, depth, alpha, beta, ply: int,
            preferred: Move, ctx: var SearchContext): SearchResult =
  if ctx.shouldStop():
    # The caller discards scores from aborted subtrees, so another NNUE pass
    # here only wastes time while the search unwinds.
    return SearchResult(score: 0, aborted: true)

  if ply >= MaxPly - 1:
    let atLimitCheck = position.inCheck(position.us)
    let atLimitMoves = position.legalMoves
    if atLimitMoves.len == 0:
      if atLimitCheck:
        return SearchResult(score: -MateScore + ply)
      return SearchResult(score: 0)
    return SearchResult(score: evaluateNNUE(position))

  # Quiescence handles repetition at the horizon. Skipping the path scan here
  # avoids doing the same repetition work twice at almost every leaf node.
  if depth <= 0:
    return quiescence(position, alpha, beta, ply, 0, ctx)

  let repeats = repetitionCount(position, ctx.path)
  if repeats >= 3:
    return SearchResult(score: 0)

  let alphaOriginal = alpha
  let repetitionSensitive = repeats > 1
  let key = positionKey(position)
  let ttEntry = if repetitionSensitive: TTEntry(valid: false) else: probeTT(ctx, key)
  var ttMove = noMove

  # Probe the TT before generating legal moves. A valid bound cutoff can
  # return immediately, avoiding move generation and check detection here.
  # Terminal positions are never stored by search, so a matching hit is safe.
  if ttEntry.valid:
    ttMove = ttEntry.bestMove
    if ttEntry.depth >= depth:
      let ttScore = scoreFromTT(ttEntry.score, ply)
      case ttEntry.bound
      of btExact:
        return SearchResult(score: ttScore,
                            line: if ttMove.isNoMove: @[] else: @[ttMove])
      of btLower:
        if ttScore >= beta:
          return SearchResult(score: ttScore,
                              line: if ttMove.isNoMove: @[] else: @[ttMove])
      of btUpper:
        if ttScore <= alpha:
          return SearchResult(score: ttScore,
                              line: if ttMove.isNoMove: @[] else: @[ttMove])

  let inCheck = position.inCheck(position.us)
  let legalMoves = position.legalMoves
  if legalMoves.len == 0:
    if inCheck:
      return SearchResult(score: -MateScore + ply)
    return SearchResult(score: 0)

  let preferredMove = if not preferred.isNoMove: preferred else: ttMove
  let ordered = orderedMoves(position, legalMoves, preferredMove, addr ctx, ply)
  let branchFactor = adaptiveBranchFactor(legalMoves, depth, inCheck)
  # Low-mobility positions have fewer alternatives, so search more of them
  # before reducing. High-mobility nodes reach LMR sooner to control growth.
  let normalLmrStart = max(3, 11 - branchFactor)
  let lmrStart =
    if ctx.winningMode and not inCheck:
      max(2, normalLmrStart - 1)
    else:
      normalLmrStart

  var bestScore = -InfinityScore
  var bestMove = noMove
  var bestLine: seq[Move]
  var currentAlpha = alpha
  var searched = 0

  for move in ordered:
    let childPosition = position.doMove(move)
    let lmrCandidate = depth >= 3 and searched >= lmrStart and not inCheck and
      not move.isCapture and move.promoted == noPiece
    # inCheck on the child is relatively expensive. Only compute it when the
    # move is quiet and late enough that LMR could actually be applied.
    let givesCheck = lmrCandidate and childPosition.inCheck(childPosition.us)
    let reducible = lmrCandidate and not givesCheck

    ctx.path.add(childPosition)
    var child: SearchResult

    if searched == 0:
      child = search(childPosition, depth - 1, -beta, -currentAlpha,
                     ply + 1, noMove, ctx)
    else:
      var reducedDepth = depth - 1
      if reducible:
        var reduction = if searched >= 7 and depth >= 5: 2 else: 1
        # When the win is confirmed, search late quiet alternatives more
        # selectively. Tactical moves, promotions, checking moves and all
        # check evasions remain exempt and are still searched normally.
        if ctx.winningMode and depth >= 5 and searched >= 6:
          inc reduction
        reducedDepth = max(1, reducedDepth - reduction)

      child = search(childPosition, reducedDepth, -currentAlpha - 1,
                     -currentAlpha, ply + 1, noMove, ctx)

      if not child.aborted:
        let probeScore = -child.score
        # Re-search moves that beat alpha, or any reduced move that improves
        # alpha, at the full depth and window.
        if probeScore > currentAlpha:
          # Verify every reduced move that improves alpha at full depth,
          # including apparent fail-highs, before accepting a cutoff.
          child = search(childPosition, depth - 1, -beta, -currentAlpha,
                         ply + 1, noMove, ctx)

    discard ctx.path.pop()

    if child.aborted:
      return SearchResult(score: 0, aborted: true)

    inc searched
    let score = -child.score
    if score > bestScore:
      bestScore = score
      bestMove = move
      bestLine.setLen(0)
      bestLine.add(move)
      for pvMove in child.line:
        bestLine.add(pvMove)

    currentAlpha = max(currentAlpha, score)
    if currentAlpha >= beta:
      if not move.isCapture and move.promoted == noPiece:
        recordQuietCutoff(ctx, move, ply, depth)
        # Discourage earlier quiet moves at this node that failed to produce
        # a cutoff. The current move is the final searched move.
        for previousIndex in 0 ..< max(0, searched - 1):
          let previousMove = ordered[previousIndex]
          if not previousMove.isCapture and previousMove.promoted == noPiece:
            let idx = historyIndex(previousMove)
            ctx.history[idx] = max(-100_000,
              ctx.history[idx] - depth * depth)
      break

  let bound =
    if bestScore <= alphaOriginal: btUpper
    elif bestScore >= beta: btLower
    else: btExact
  if not repetitionSensitive:
    storeTT(ctx, key, depth, bestScore, ply, bound, bestMove)
  SearchResult(score: bestScore, line: bestLine)

proc adaptiveDepth(position: Position, legalMoves: seq[Move],
                   budget: float): int =
  ## Conservative automatic target. MaxAdaptiveDepth remains the hard ceiling
  ## for explicit `go depth N` searches, but normal searches do not automatically
  ## jump to that ceiling after reaching this target.
  let legalCount = legalMoves.len
  let tacticalCount = countTacticalMoves(legalMoves)

  # Use the available clock more effectively. A 3+2 game normally gives
  # this engine several seconds per move, so a fixed depth target of 5-6 was
  # leaving much of the allotted time unused against stronger engines.
  # This is only a target: the existing deadline and iteration estimator still
  # stop the search before it overruns the move budget.
  result = 4
  if position.inCheck(position.us):
    inc result
  if tacticalCount >= 3:
    inc result

  # Search depth is expensive with full-width interior nodes. Prefer finishing
  # a reliable iteration over targeting a depth that regularly consumes the
  # entire move clock.
  if budget >= 3.0:
    inc result
  if budget >= 10.0:
    inc result
  if budget >= 25.0:
    inc result
  if legalCount >= 35 and budget < 6.0:
    result = min(result, 6)

  if budget > 0.0:
    if budget < 0.15:
      result = min(result, 2)
    elif budget < 0.40:
      result = min(result, 3)
    elif budget < 1.0:
      result = min(result, 4)

  result = max(2, min(MaxAdaptiveDepth, result))

proc canStartNextIteration(startedAt, budget: float,
                           previousIterationSeconds, growthFactor: float,
                           depth: int): bool =
  if budget <= 0.0:
    # With no clock/movetime supplied, use a conservative adaptive target
    # instead of trying to reach depth 28 without a deadline.
    return depth < 8

  let elapsed = epochTime() - startedAt
  let remaining = budget - elapsed
  if remaining <= 0.0:
    return false

  # Learn the actual iteration growth for this position. Clamp the estimate
  # to avoid overreacting to noisy shallow iterations, and retain a deadline
  # margin for returning the last fully completed iteration.
  let multiplier = max(2.0, min(4.5, growthFactor * 1.15))
  let estimatedNext = max(0.01, previousIterationSeconds * multiplier)
  remaining > estimatedNext * 1.20

proc searchBudget(params: GoParams, position: Position): float =
  if params.limit.movetimeSeconds.isSome:
    return max(0.01, params.limit.movetimeSeconds.get * 0.95)

  let remaining = params.limit.timeSeconds[position.us]
  if remaining < float.high / 2:
    let increment = params.limit.incSeconds[position.us]
    return max(0.01, min(remaining * 0.07 + increment * 0.65,
                         max(0.01, remaining * 0.20)))
  0.0

method onGo(engine: MyEngine, params: GoParams): Move =
  let position = params.game.currentPosition
  let legalMoves = position.legalMoves
  if legalMoves.len == 0:
    return noMove

  var rootMoves = legalMoves
  if params.searchMoves.len > 0:
    rootMoves = @[]
    for move in legalMoves:
      if move in params.searchMoves:
        rootMoves.add(move)
  if rootMoves.len == 0:
    return noMove

  let budget = searchBudget(params, position)
  let automaticSearch = params.limit.depth == int.high
  let limitStrengthRequested = engine.limitStrength and
    engine.limitElo < EstimatedEngineElo

  var requestedRank = 1
  if limitStrengthRequested:
    var randomState = cast[uint64](positionKey(position)) xor
      uint64(epochTime() * 1_000_000.0) xor uint64(engine.moveCount + 1)
    if randomState == 0'u64:
      randomState = 0x9E3779B97F4A7C15'u64
    let randomUnit = float(nextRandom(randomState) shr 11) / 9007199254740992.0
    let noise = randomUnit - 0.5 # Uniform noise in [-0.5, +0.5).
    let eloRatio = float(EstimatedEngineElo) / float(engine.limitElo)
    requestedRank = max(1, int(eloRatio + noise + 0.5))

  # Exact root ranking is only required when the selected rank is below first.
  # A random rank of 1 keeps the normal fast PVS path.
  let rankedSearch = limitStrengthRequested and requestedRank > 1
  let targetDepth = if automaticSearch:
    MaxAdaptiveDepth
  else:
    max(1, min(MaxAdaptiveDepth, params.limit.depth))
  let adaptiveTarget = adaptiveDepth(position, legalMoves, budget)

  let rootInCheck = position.inCheck(position.us)
  let rootTacticalCount = countTacticalMoves(rootMoves)

  # A previously confirmed win is retained only while the current static
  # evaluation still shows a large advantage. Dynamic/checking positions
  # temporarily disable conversion mode rather than reducing tactical search.
  if engine.winningMode and
     (evaluateNNUE(position) < WinningKeepScore or rootInCheck):
    engine.winningMode = false
    engine.winningStreak = 0

  var winningMode = automaticSearch and engine.winningMode and
    not rootInCheck and rootTacticalCount <= 4
  let effectiveAdaptiveTarget =
    if winningMode: max(3, adaptiveTarget - 1)
    else: adaptiveTarget

  engine.moveCount.inc()

  var ctx = SearchContext(
    stopFlag: params.stopFlag,
    deadline: if budget > 0.0: epochTime() + budget else: 0.0,
    nodeLimit: params.limit.nodes,
    path: params.game.positions,
    tt: (if engine.tt.len == TTSize: engine.tt else: newSeq[TTEntry](TTSize)),
    winningMode: winningMode
  )
  engine.tt = ctx.tt

  # Keep quiet-move history between moves, but decay it so old preferences do
  # not dominate new positions. Killer moves are still reset per search.
  for i in 0 ..< HistorySize:
    engine.history[i] = engine.history[i] div 2
  ctx.history = engine.history

  for ply in 0 ..< MaxPly:
    ctx.killers[ply][0] = noMove
    ctx.killers[ply][1] = noMove
  # Automatic searches begin at the adaptive target. If a completed iteration
  # reveals instability, allow at most two extra plies, but only when the same
  # time-budget estimator says another iteration is affordable. The deadline
  # and allocated budget are unchanged.
  let extensionCeiling = min(MaxAdaptiveDepth, adaptiveTarget + 2)
  var maxDepthThisSearch =
    if automaticSearch: effectiveAdaptiveTarget
    else: targetDepth
  maxDepthThisSearch = min(MaxAdaptiveDepth, maxDepthThisSearch)

  var bestMove = rootMoves[0]
  var previousBest = noMove
  var previousScore = 0
  var havePreviousScore = false
  let searchStartedAt = epochTime()
  var previousIterationSeconds = 0.02
  var iterationGrowth = 3.0

  var depth = 1
  while depth <= maxDepthThisSearch:
    if ctx.stopped:
      break
    if depth > 1 and budget > 0.0 and
       not canStartNextIteration(searchStartedAt, budget,
                                previousIterationSeconds, iterationGrowth,
                                depth - 1):
      break
    let iterationStartedAt = epochTime()

    let ordered = orderedMoves(position, rootMoves, previousBest, addr ctx, 0)
    var bestScore = -InfinityScore
    var iterationBest = noMove
    var currentAlpha = -InfinityScore
    var line: seq[Move]
    var searched = 0

    # Aspiration window around the previous completed score. If it fails,
    # redo the iteration with a full window; time is still capped by deadline.
    var window = if depth >= 3 and not rankedSearch: 40 else: InfinityScore
    var alpha = if window == InfinityScore: -InfinityScore else: max(-InfinityScore, previousScore - window)
    var beta = if window == InfinityScore: InfinityScore else: min(InfinityScore, previousScore + window)
    var retryFullWindow = false
    var iterationRootScores = newSeqOfCap[RootMoveScore](ordered.len)

    while true:
      bestScore = -InfinityScore
      iterationBest = noMove
      currentAlpha = alpha
      line.setLen(0)
      iterationRootScores.setLen(0)
      searched = 0

      for move in ordered:
        let childPosition = position.doMove(move)
        ctx.path.add(childPosition)
        var child: SearchResult

        if rankedSearch:
          # To select the actual N-th best move, every legal root candidate
          # needs a comparable score. A full root window produces an exact
          # score (rather than the fail-low bounds from ordinary PVS).
          child = search(childPosition, depth - 1, -InfinityScore,
                         InfinityScore, 1, noMove, ctx)
        elif searched == 0:
          child = search(childPosition, depth - 1, -beta, -currentAlpha,
                         1, noMove, ctx)
        else:
          child = search(childPosition, depth - 1, -currentAlpha - 1,
                         -currentAlpha, 1, noMove, ctx)
          if not child.aborted and -child.score > currentAlpha and -child.score < beta:
            child = search(childPosition, depth - 1, -beta, -currentAlpha,
                           1, noMove, ctx)

        discard ctx.path.pop()
        if child.aborted:
          break
        inc searched

        let score = -child.score
        if rankedSearch:
          var candidateLine = newSeqOfCap[Move](child.line.len + 1)
          candidateLine.add(move)
          for pvMove in child.line:
            candidateLine.add(pvMove)
          iterationRootScores.add(RootMoveScore(
            move: move,
            score: score,
            line: candidateLine
          ))
        if score > bestScore:
          bestScore = score
          iterationBest = move
          line.setLen(0)
          line.add(move)
          for pvMove in child.line:
            line.add(pvMove)
        currentAlpha = max(currentAlpha, score)

      if ctx.stopped or searched == 0:
        break
      if not rankedSearch and (bestScore <= alpha or bestScore >= beta):
        if retryFullWindow:
          break
        alpha = -InfinityScore
        beta = InfinityScore
        retryFullWindow = true
        continue
      break

    if ctx.stopped:
      break

    if not iterationBest.isNoMove:
      let scoreSwing = if havePreviousScore: abs(bestScore - previousScore) else: 0
      let bestMoveChanged = not previousBest.isNoMove and iterationBest != previousBest

      var reportedMove = iterationBest
      var reportedScore = bestScore
      var reportedLine = line
      if rankedSearch and iterationRootScores.len > 0:
        iterationRootScores.sort(proc(a, b: RootMoveScore): int =
          cmp(b.score, a.score))
        let selectedIndex = min(requestedRank - 1, iterationRootScores.len - 1)
        let selected = iterationRootScores[selectedIndex]
        reportedMove = selected.move
        reportedScore = selected.score
        reportedLine = selected.line

      bestMove = reportedMove
      previousBest = iterationBest
      previousScore = bestScore
      havePreviousScore = true
      sendUciInfo(
        UciInfo(
          depth: some(depth),
          nodes: some(ctx.nodes),
          score: some(Score(kind: skCp, cp: reportedScore)),
          pv: some(reportedLine)
        ),
        position
      )
      let completedIterationSeconds = max(0.001, epochTime() - iterationStartedAt)
      let observedGrowth = completedIterationSeconds / max(0.001, previousIterationSeconds)
      iterationGrowth = 0.5 * iterationGrowth +
        0.5 * max(1.5, min(4.5, observedGrowth))
      previousIterationSeconds = completedIterationSeconds

      if automaticSearch:
        let calmRoot = not rootInCheck and rootTacticalCount <= 4
        let stableWinningIteration =
          calmRoot and depth >= WinningMinDepth and
          bestScore >= WinningEnableScore and
          scoreSwing <= 80 and not bestMoveChanged

        if stableWinningIteration:
          inc engine.winningStreak
        elif bestScore < WinningKeepScore or scoreSwing >= 180 or not calmRoot:
          engine.winningStreak = 0
        else:
          engine.winningStreak = min(engine.winningStreak, 1)

        if not winningMode and engine.winningStreak >= 2:
          winningMode = true
          engine.winningMode = true
          ctx.winningMode = true
          # Do not begin another expensive iteration just to reconfirm a
          # win already stable at the current depth. The last completed
          # iteration remains the move's score/PV.
          maxDepthThisSearch = min(maxDepthThisSearch, depth)
        elif winningMode and
             (bestScore < WinningKeepScore or scoreSwing >= 180):
          winningMode = false
          engine.winningMode = false
          engine.winningStreak = 0
          ctx.winningMode = false

      # A large score swing is the strongest signal that the search has not
      # settled. A changing PV move is weaker evidence, so use it only when
      # the root has several tactical moves. Extend gradually, never straight
      # to the global ceiling, and never beyond the existing time budget.
      if automaticSearch and budget > 0.0 and depth >= 3:
        let scoreUnstable = scoreSwing >= 120
        let pvUnstable = bestMoveChanged and rootTacticalCount >= 3
        if (scoreUnstable or pvUnstable) and maxDepthThisSearch < extensionCeiling:
          maxDepthThisSearch = min(extensionCeiling, maxDepthThisSearch + 1)

    inc depth

  engine.history = ctx.history
  bestMove

method onSetOption(engine: MyEngine, name, value: string) {.gcsafe.} =
  case name.toLowerAscii()
  of "uci_limitstrength":
    let normalized = value.toLowerAscii()
    engine.limitStrength = normalized in ["true", "1", "on"]
  of "uci_elo":
    try:
      engine.limitElo = max(MinLimitElo, min(MaxLimitElo, parseInt(value)))
    except ValueError:
      discard # Ignore malformed values; retain the previous setting.
  else:
    discard

method onNewGame(engine: MyEngine) =
  engine.moveCount = 0
  engine.winningMode = false
  engine.winningStreak = 0
  for i in 0 ..< HistorySize:
    engine.history[i] = 0

try:
  setCurrentDir(getAppDir())

  proc setvbuf(stream: pointer, buf: pointer, mode: cint,
               size: csize_t): cint {.importc, header: "<stdio.h>".}
  discard setvbuf(stdout, nil, 2, 0)
  discard setvbuf(stdin, nil, 0, 0)

  initNNUE("nn-82215d0fd0df.nnue")

  var server = newUciServer(
    name = "Lightning-762",
    author = "Aaraf",
    engine = MyEngine(
      moveCount: 0,
      tt: newSeq[TTEntry](TTSize),
      winningMode: false,
      winningStreak: 0,
      limitStrength: false,
      limitElo: EstimatedEngineElo
    ),
    options = [
      EngineOption(
        name: "UCI_LimitStrength",
        kind: eotCheck,
        defaultBool: false
      ),
      EngineOption(
        name: "UCI_Elo",
        kind: eotSpin,
        defaultInt: EstimatedEngineElo,
        minVal: MinLimitElo,
        maxVal: MaxLimitElo
      )
    ]
  )

  while true:
    try:
      let rawInput = readLine(stdin)
      let command = rawInput.strip(chars = {'\r', '\n', ' '})
      if not server.dispatchCommand(command):
        server.finalize()
        break
    except EOFError:
      server.finalize()
      break
except CatchableError:
  raise
