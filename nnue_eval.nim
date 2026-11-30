import nimchess/[position, strchess]
import std/locks

{.passC: "-O3 -msse2 -msse3 -mavx".}
{.compile: "nnue.cpp".}
{.compile: "misc.cpp".}

proc nnue_init(filename: cstring) {.importc: "nnue_init", cdecl.}
proc nnue_evaluate_fen(fen: cstring): cint {.importc: "nnue_evaluate_fen", cdecl.}

proc initNNUE*(netPath: string) =
  nnue_init(netPath.cstring)
  echo "NNUE loaded."

var evalLock: Lock
initLock(evalLock)

proc evaluateNNUE*(position: Position): int =
  acquire(evalLock)
  defer: release(evalLock)
  
  # Grab the real FEN string from nimchess's strchess module
  let fen = $position # Wait, let's use the strchess string conversion or fen proc exported by strchess
  # If $ works now with strchess imported, or if strchess exposes a specific fen proc:
  let fenStr = fen(position) # or whatever strchess exposes for position-to-string
  
  int(nnue_evaluate_fen(fenStr.cstring))
