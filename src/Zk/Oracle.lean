import Mathlib.Algebra.Polynomial.Roots
import Zk.Chance

/-- One answer of a random table is a root of a nonzero polynomial, chosen from the other answers, with chance at most
`d / |F|`. -/
theorem
  chance_root_le
    {F       : Type}
    {Query   : Type}
    {d       : ℕ}
    [Field F]
    [Fintype F]
    [Fintype Query]
    [DecidableEq Query]
    (query   : Query)
    (attempt : ({other // other ≠ query} → F) → Polynomial F)
    (nonzero : ∀ rest, attempt rest ≠ 0)
    (bounded : ∀ rest, (attempt rest).natDegree ≤ d)
  :
    chance (fun table : Query → F => (attempt fun other => table other).IsRoot (table query)) ≤ d / Fintype.card F
  :=
    by
    classical
    refine (chance_equiv (Equiv.piSplitAt query fun _ => F) fun pair => (attempt pair.2).IsRoot pair.1).trans_le ?_
    refine chance_prod_le _ fun rest => ?_
    rw [chance, Finset.nnratCast_dens]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    refine (Polynomial.card_le_degree_of_subset_roots fun point member => ?_).trans (bounded rest)
    exact (Polynomial.mem_roots (nonzero rest)).mpr (Finset.mem_filter.mp member).2
