# lean-unionfind

[![CI](https://github.com/sjqlean/lean-unionfind/actions/workflows/ci.yml/badge.svg)](https://github.com/sjqlean/lean-unionfind/actions/workflows/ci.yml)

Verified Union-Find (Disjoint Set Union) for Lean 4. Pure, dependency-free.
Zero `sorry`. Headline theorems depend only on `[propext, Classical.choice, Quot.sound]`.

## API

```lean
import UnionFind
open UnionFind

def mkUF (n : Nat) : UF          -- n disjoint singletons
def find (uf : UF) (x : Nat) : Nat      -- representative of x's class
def union (uf : UF) (x y : Nat) : UF    -- merge classes of x and y
def connected (uf : UF) (x y : Nat) : Bool  -- true iff same class
```

## Theorems

| Theorem | Statement |
|---------|-----------|
| `find_mkUF` | `find (mkUF n) x = x` — fresh UF: every element is its own root |
| `connected_refl_mkUF` | `connected (mkUF n) x x = true` |
| `connected_symm` | `connected uf x y = connected uf y x` (for any `uf`) |
| `mkUF_wellFormed` | Fresh UF satisfies `findInRange`, `findIdempotent`, `connectedRefl`, `connectedSymm` |

## Demo

```
lake exe demo
```

```
=== lean-unionfind demo ===

Create union-find for 5 elements {0,1,2,3,4}:
  Initial: [0, 1, 2, 3, 4]

union(0,1), union(2,3):
  After: [0, 0, 2, 2, 4]
  connected(0,1) = true
  connected(2,3) = true
  connected(0,2) = false

union(1,2):
  After: [0, 0, 0, 0, 4]
  connected(0,3) = true  (transitively)
  connected(0,4) = false  (4 still separate)

Done.
```

## Build

```bash
lake build && lake exe test && lake exe demo
```

## Layout

```
UnionFind/Defs.lean     -- executable UF (find with path compression, union by rank)
UnionFind/Spec.lean     -- WellFormed predicate (equivalence-relation properties)
UnionFind/Proofs.lean   -- theorems, zero sorry, axiom-clean
TestVectors.lean        -- 12 reference-vector tests
```

## License

MIT
