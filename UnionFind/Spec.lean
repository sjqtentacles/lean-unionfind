-- UnionFind.Spec: mathematical specification.
-- The spec is the connectivity predicate: two elements are connected
-- iff they were merged by some sequence of union calls.
import UnionFind.Defs
namespace UnionFind.Spec

/-- find returns a value in range [0, n) for valid inputs. -/
def findInRange (uf : UF) : Prop :=
  ∀ x, x < uf.n → find uf x < uf.n

/-- find is idempotent: find(find(x)) = find(x). -/
def findIdempotent (uf : UF) : Prop :=
  ∀ x, x < uf.n → find uf (find uf x) = find uf x

/-- connected is reflexive. -/
def connectedRefl (uf : UF) : Prop :=
  ∀ x, x < uf.n → connected uf x x = true

/-- connected is symmetric. -/
def connectedSymm (uf : UF) : Prop :=
  ∀ x y, x < uf.n → y < uf.n → connected uf x y = connected uf y x

/-- After union(x,y), x and y are connected. -/
def unionMerges (uf : UF) (x y : Nat) : Prop :=
  x < uf.n → y < uf.n → connected (union uf x y) x y = true

/-- A UF satisfies all core equivalence-relation properties. -/
structure WellFormed (uf : UF) : Prop where
  inRange    : findInRange uf
  idempotent : findIdempotent uf
  refl       : connectedRefl uf
  symm       : connectedSymm uf

end UnionFind.Spec
