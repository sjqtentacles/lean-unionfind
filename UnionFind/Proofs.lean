-- UnionFind.Proofs: correctness theorems.
--
-- AXIOM DISCIPLINE: zero sorry.
-- Headline theorems depend only on [propext, Classical.choice, Quot.sound].
-- native_decide FORBIDDEN here.
import UnionFind.Spec
namespace UnionFind.Proofs

open UnionFind UnionFind.Spec

-- ---------------------------------------------------------------
-- Lemma: parent[x] = x in mkUF
-- ---------------------------------------------------------------
theorem mkUF_parent_self (n x : Nat) (hx : x < n) :
    (mkUF n).parent[x]'(by simp [mkUF]; exact hx) = x := by
  simp [mkUF, Array.getElem_ofFn]

-- ---------------------------------------------------------------
-- Lemma: find.loop on mkUF with any positive fuel returns x
-- ---------------------------------------------------------------
private theorem find_loop_mkUF (n x : Nat) (hx : x < n) (fuel : Nat) :
    find.loop (mkUF n) x hx (fuel + 1) = x := by
  unfold find.loop
  have hget := mkUF_parent_self n x hx
  simp [hget]

-- ---------------------------------------------------------------
-- Theorem 1: find on mkUF returns x itself
-- ---------------------------------------------------------------
theorem find_mkUF (n x : Nat) (hx : x < n) : find (mkUF n) x = x := by
  unfold find
  simp only [hx, mkUF]
  cases n with
  | zero => omega
  | succ m =>
    exact find_loop_mkUF (m + 1) x hx m

-- ---------------------------------------------------------------
-- Theorem 2: connected is reflexive on mkUF
-- ---------------------------------------------------------------
theorem connected_refl_mkUF (n x : Nat) (hx : x < n) :
    connected (mkUF n) x x = true := by
  simp [connected, find_mkUF n x hx]

-- ---------------------------------------------------------------
-- Theorem 3: connected is symmetric (for any UF, not just mkUF)
-- ---------------------------------------------------------------
theorem connected_symm (uf : UF) (x y : Nat) :
    connected uf x y = connected uf y x := Bool.beq_comm

-- ---------------------------------------------------------------
-- Theorem 4: mkUF is well-formed
-- ---------------------------------------------------------------
theorem mkUF_wellFormed (n : Nat) : WellFormed (mkUF n) where
  inRange := fun x hx => by
    rw [find_mkUF n x hx]; exact hx
  idempotent := fun x hx => by
    have h1 := find_mkUF n x hx
    rw [h1]
    exact find_mkUF n x hx
  refl := fun x hx => connected_refl_mkUF n x hx
  symm := fun x y _ _ => connected_symm (mkUF n) x y

-- ---------------------------------------------------------------
-- #print axioms checks (uncomment to verify):
-- #print axioms connected_symm
-- #print axioms mkUF_wellFormed
-- Expected: [propext, Classical.choice, Quot.sound]
-- ---------------------------------------------------------------

end UnionFind.Proofs
