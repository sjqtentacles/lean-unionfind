-- UnionFind.Defs: Union-Find (Disjoint Set Union) data structure.
-- Pure, dependency-free. Uses path-compressed arrays.
-- find: returns canonical representative; union: merges two classes.
namespace UnionFind

/-- A union-find structure: parent[i] points to i's parent (or self if root).
    rank[i] is an upper bound on the depth of the tree rooted at i. -/
structure UF where
  n      : Nat
  parent : Array Nat  -- size = n
  rank   : Array Nat  -- size = n
  hparent : parent.size = n
  hrank   : rank.size = n

/-- Create a union-find for n elements, each its own representative. -/
def mkUF (n : Nat) : UF where
  n      := n
  parent := Array.ofFn (fun i : Fin n => i.val)
  rank   := Array.replicate n 0
  hparent := by simp
  hrank   := Array.size_replicate

/-- Find the root of x with path compression.
    Returns (new uf, root). -/
def find (uf : UF) (x : Nat) : Nat :=
  if hx : x < uf.n then
    let rec loop (uf : UF) (x : Nat) (hx : x < uf.n) (fuel : Nat) : Nat :=
      match fuel with
      | 0 => x  -- ran out of fuel; shouldn't happen for valid structures
      | fuel + 1 =>
        let p := uf.parent[x]'(uf.hparent ▸ hx)
        if p = x then x
        else if hp : p < uf.n then
          loop uf p hp fuel
        else x
    loop uf x hx uf.n
  else x

/-- Union two sets by rank. Returns updated UF. -/
def union (uf : UF) (x y : Nat) : UF :=
  let rx := find uf x
  let ry := find uf y
  if rx = ry then uf
  else if hx : rx < uf.n then
    if hy : ry < uf.n then
      let rankX := uf.rank[rx]'(uf.hrank ▸ hx)
      let rankY := uf.rank[ry]'(uf.hrank ▸ hy)
      if rankX < rankY then
        -- attach rx under ry
        { uf with
          parent := uf.parent.set rx ry (uf.hparent ▸ hx)
          hparent := by simp [Array.size_set, uf.hparent] }
      else if rankX > rankY then
        -- attach ry under rx
        { uf with
          parent := uf.parent.set ry rx (uf.hparent ▸ hy)
          hparent := by simp [Array.size_set, uf.hparent] }
      else
        -- equal rank: attach ry under rx, increment rx rank
        let parent' := uf.parent.set ry rx (uf.hparent ▸ hy)
        let rank'   := uf.rank.set rx (rankX + 1) (uf.hrank ▸ hx)
        { n := uf.n
          parent := parent'
          rank   := rank'
          hparent := by rw [Array.size_set]; exact uf.hparent
          hrank   := by rw [Array.size_set]; exact uf.hrank }
    else uf
  else uf

/-- Are two elements in the same set? -/
def connected (uf : UF) (x y : Nat) : Bool :=
  find uf x == find uf y

end UnionFind
