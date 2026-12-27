import Zk.Chance
import Zk.Odds

variable
  {F : Type}
  [Field F]

/-- `N` attempts at a root, each a nonzero polynomial of degree at most `d` chosen from the other answers. -/
structure
  Grind
    (F : Type)
    [Field F]
    (N : ℕ)
    (d : ℕ)
  where
    attempt : (index : Fin N) → ({other // other ≠ index} → F) → Polynomial F
    nonzero : ∀ index rest, attempt index rest ≠ 0
    bounded : ∀ index rest, (attempt index rest).natDegree ≤ d

/-- Some attempt lands its answer on a root. -/
def
  Grind.Lucky
    {N     : ℕ}
    {d     : ℕ}
    (grind : Grind F N d)
    (table : Fin N → F)
  :
    Prop
  :=
    ∃ index, (grind.attempt index fun other => table other).IsRoot (table index)

/-- A lucky table is rare: `N` attempts of degree `d` find a root with chance at most `N d / |F|`. -/
theorem
  Grind.rare
    [Fintype F]
    {N     : ℕ}
    {d     : ℕ}
    (grind : Grind F N d)
  :
    chance grind.Lucky ≤ (N * d : ℕ) / Fintype.card F
  :=
    by
    classical
    refine chance_le_share Fintype.card_pos ?_
    unfold Grind.Lucky
    convert grinding grind.attempt grind.nonzero grind.bounded
