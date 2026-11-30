## Source and licensing

This program includes adapted NNUE code derived from
[dshawul/nnue-probe](https://github.com/dshawul/nnue-probe),
which originates in [CFish](https://github.com/syzygy1/Cfish), and uses
[Stockfish](https://github.com/official-stockfish/Stockfish) NNUE support
and network files.

Lightning-762 is licensed under GPL-3.0. See `LICENSE` and
`THIRD-PARTY-NOTICES.md`.

# Lightning-762
Lîghtnîng-762 is a chess engine designed by AarafGaming.
It is made for speed. It is aggressive, though it was not built for it. It has multiple speed optimizations. One of which that most if not all other engines dont have: A winning mode. This makes it switch to a faster search once winning completely. Coded in Nim.

# Extra
I know how to design a chess engine but not code one. I asked AI to make the chess engine but I designed it.

# Building
install the nimchess library

in nimchess/uciserver, change `let command = readLine(stdin)` to `let command = readLine(stdin).strip(chars = {'\r', '\n', ' '})`

in nimchess/uciserver, make finalize exportable by changing `proc finalize(server: var UciServer)` to `proc finalize*(server: var UciServer)`

in nimchess/uciserver, make dispatchCommand exportable by changing `proc dispatchCommand(server: var UciServer, command: string): bool =` to `proc dispatchCommand*(server: var UciServer, command: string): bool =`

After that, run the build command. I use nim c -d:release --opt:speed -d:flto Lightning-762.nim. If you want speed optimizations tailored to your system, use nim c -d:release --opt:speed -d:flto --passC:"-march=native" Lightning-762.nim
