import UnionFind

open UnionFind

def main : IO Unit := do
  IO.println "=== lean-unionfind demo ==="
  IO.println ""
  IO.println "Create union-find for 5 elements {0,1,2,3,4}:"
  let uf0 := mkUF 5
  IO.println s!"  Initial: {(List.range 5).map (find uf0)}"
  IO.println ""
  IO.println "union(0,1), union(2,3):"
  let uf1 := union (union uf0 0 1) 2 3
  IO.println s!"  After: {(List.range 5).map (find uf1)}"
  IO.println s!"  connected(0,1) = {connected uf1 0 1}"
  IO.println s!"  connected(2,3) = {connected uf1 2 3}"
  IO.println s!"  connected(0,2) = {connected uf1 0 2}"
  IO.println ""
  IO.println "union(1,2):"
  let uf2 := union uf1 1 2
  IO.println s!"  After: {(List.range 5).map (find uf2)}"
  IO.println s!"  connected(0,3) = {connected uf2 0 3}  (transitively)"
  IO.println s!"  connected(0,4) = {connected uf2 0 4}  (4 still separate)"
  IO.println ""
  IO.println "Done."
