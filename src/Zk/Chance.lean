import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Style
import Zk.Odds

variable
  {F : Type}
  [Field F]
  [Fintype F]
  [DecidableEq F]

/-- A nonzero polynomial vanishes at no more points than its degree. -/
theorem
  roots_card
    {poly    : Polynomial F}
    (nonzero : poly ≠ 0)
  :
    (Finset.univ.filter poly.IsRoot).card ≤ poly.natDegree
  :=
    by
    calc
      (Finset.univ.filter poly.IsRoot).card ≤ poly.roots.toFinset.card :=
        Finset.card_le_card fun point member =>
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nonzero).mpr (Finset.mem_filter.mp member).2)
      _ ≤ poly.roots.card := Multiset.toFinset_card_le _
      _ ≤ poly.natDegree := Polynomial.card_roots' _

/-- Moving the answer to this attempt to the front leaves the count unchanged. -/
theorem
  split_card
    {N       : ℕ}
    (index   : Fin N)
    (attempt : ({other // other ≠ index} → F) → Polynomial F)
  :
    (Finset.univ.filter fun table : Fin N → F => (attempt fun other => table other).IsRoot (table index)).card
      = (Finset.univ.filter fun pair : F × ({other // other ≠ index} → F) => (attempt pair.2).IsRoot pair.1).card
  :=
    by
    let split := Equiv.piSplitAt index fun _ => F
    refine Finset.card_bij (fun table _ => split table) (by simp [split]) (fun _ _ _ _ same => split.injective same) ?_
    intro pair member
    refine ⟨split.symm pair, ?_, split.apply_symm_apply pair⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at member ⊢
    convert member using 2
    · funext other
      simp [split, other.property]
    · simp [split]

/-- For each choice of the other answers, at most `d` answers to this attempt are unlucky. -/
theorem
  fiber_card
    {N       : ℕ}
    {d       : ℕ}
    {index   : Fin N}
    (attempt : ({other // other ≠ index} → F) → Polynomial F)
    (nonzero : ∀ rest, attempt rest ≠ 0)
    (bounded : ∀ rest, (attempt rest).natDegree ≤ d)
  :
    (Finset.univ.filter fun pair : F × ({other // other ≠ index} → F) => (attempt pair.2).IsRoot pair.1).card
      ≤ Fintype.card ({other // other ≠ index} → F) * d
  :=
    by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    calc
      _ ≤ ∑ _rest : {other // other ≠ index} → F, d :=
        Finset.sum_le_sum fun rest _ =>
          (Finset.card_filter (fun point => (attempt rest).IsRoot point) Finset.univ).symm.trans_le
            ((roots_card (nonzero rest)).trans (bounded rest))
      _ = Fintype.card ({other // other ≠ index} → F) * d := by simp

/-- One attempt: the challenges on which a polynomial chosen from the other answers is unlucky. -/
theorem
  attempt_card
    {N       : ℕ}
    {d       : ℕ}
    (index   : Fin N)
    (attempt : ({other // other ≠ index} → F) → Polynomial F)
    (nonzero : ∀ rest, attempt rest ≠ 0)
    (bounded : ∀ rest, (attempt rest).natDegree ≤ d)
  :
    (Finset.univ.filter fun table : Fin N → F => (attempt fun other => table other).IsRoot (table index)).card
      * Fintype.card F ≤ d * Fintype.card (Fin N → F)
  :=
    by
    rw [split_card, Fintype.card_congr (Equiv.piSplitAt index fun _ => F), Fintype.card_prod]
    calc
      _ ≤ Fintype.card ({other // other ≠ index} → F) * d * Fintype.card F :=
        Nat.mul_le_mul_right _ (fiber_card attempt nonzero bounded)
      _ = d * (Fintype.card F * Fintype.card ({other // other ≠ index} → F)) := by ring

/-- Grinding: `N` attempts, each unlucky with chance at most `d / |F|`, all win with chance at most `N * d / |F|`. -/
theorem
  grinding
    {N       : ℕ}
    {d       : ℕ}
    (attempt : (index : Fin N) → ({other // other ≠ index} → F) → Polynomial F)
    (nonzero : ∀ index rest, attempt index rest ≠ 0)
    (bounded : ∀ index rest, (attempt index rest).natDegree ≤ d)
  :
    (Finset.univ.filter fun table : Fin N → F =>
        ∃ index, (attempt index fun other => table other).IsRoot (table index)).card
      * Fintype.card F ≤ N * d * Fintype.card (Fin N → F)
  :=
    by
    let lucky := fun index : Fin N =>
      Finset.univ.filter fun table : Fin N → F => (attempt index fun other => table other).IsRoot (table index)
    have covered :
        (Finset.univ.filter fun table : Fin N → F =>
            ∃ index, (attempt index fun other => table other).IsRoot (table index))
          ⊆ Finset.univ.biUnion lucky :=
      fun table member => by simpa [lucky] using member
    calc
      _ ≤ (∑ index, (lucky index).card) * Fintype.card F :=
        Nat.mul_le_mul_right _ ((Finset.card_le_card covered).trans Finset.card_biUnion_le)
      _ = ∑ index, (lucky index).card * Fintype.card F := Finset.sum_mul _ _ _
      _ ≤ ∑ _index : Fin N, d * Fintype.card (Fin N → F) :=
        Finset.sum_le_sum fun index _ => attempt_card index (attempt index) (nonzero index) (bounded index)
      _ = N * d * Fintype.card (Fin N → F) := by simp [mul_assoc]

omit [DecidableEq F] in
/-- A lucky point is rare: `N` attempts of degree `d` find a root with chance at most `N d / |F|`. -/
theorem
  lucky
    {N       : ℕ}
    {d       : ℕ}
    (attempt : (index : Fin N) → ({other // other ≠ index} → F) → Polynomial F)
    (nonzero : ∀ index rest, attempt index rest ≠ 0)
    (bounded : ∀ index rest, (attempt index rest).natDegree ≤ d)
  :
    chance (fun table : Fin N → F => ∃ index, (attempt index fun other => table other).IsRoot (table index)) ≤
      (N * d : ℕ) / Fintype.card F
  :=
    by
    classical
    refine chance_le_share Fintype.card_pos ?_
    convert grinding attempt nonzero bounded
