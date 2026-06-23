-- TestVectors.lean: reference-vector tests for lean-unionfind.
-- native_decide is allowed here (tests, not proofs).
import UnionFind

open UnionFind

private def check [Repr α] [DecidableEq α] (name : String) (expected actual : α) : IO Unit := do
  if expected == actual then IO.println s!"  ok   {name}"
  else
    IO.println s!"  FAIL {name}: expected {repr expected} got {repr actual}"
    IO.Process.exit 1

def runTests : IO Unit := do
  IO.println "UnionFind reference tests:"
  let uf := mkUF 6

  -- Initially nothing is connected
  check "0-1 not connected initially" false (connected uf 0 1)
  check "0-0 self-connected"          true  (connected uf 0 0)
  check "5-5 self-connected"          true  (connected uf 5 5)

  -- Union(0,1): 0 and 1 become connected
  let uf1 := union uf 0 1
  check "0-1 connected after union"   true  (connected uf1 0 1)
  check "1-0 symmetric"               true  (connected uf1 1 0)
  check "0-2 still separate"          false (connected uf1 0 2)

  -- Union(2,3): 2 and 3 become connected
  let uf2 := union uf1 2 3
  check "2-3 connected"               true  (connected uf2 2 3)
  check "0-2 still separate"          false (connected uf2 0 2)

  -- Union(1,2): now {0,1,2,3} all connected
  let uf3 := union uf2 1 2
  check "0-3 connected transitively"  true  (connected uf3 0 3)
  check "1-3 connected transitively"  true  (connected uf3 1 3)
  check "0-4 still separate"          false (connected uf3 0 4)

  -- Find is idempotent
  let r0 := find uf3 0
  check "find idempotent on 0"        r0    (find uf3 r0)

  IO.println "All tests passed."
