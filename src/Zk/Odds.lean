import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Style

open scoped Classical in
/-- The chance of an event when the outcome is drawn uniformly. -/
noncomputable def
  chance
    {Outcome : Type}
    [Fintype Outcome]
    (event   : Outcome → Prop)
  :
    ℚ
  :=
    (Finset.univ.filter event).card / Fintype.card Outcome

open scoped Classical in
/-- A count bounded by a share of the whole is a chance bounded by that share. -/
theorem
  chance_le_share
    {Outcome : Type}
    [Fintype Outcome]
    [Nonempty Outcome]
    {event   : Outcome → Prop}
    {share   : ℕ}
    {whole   : ℕ}
    (positive : 0 < whole)
    (counted  : (Finset.univ.filter event).card * whole ≤ share * Fintype.card Outcome)
  :
    chance event ≤ share / whole
  :=
    by
    rw [chance, div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast positive)]
    exact_mod_cast counted

open scoped Classical in
/-- A count bounded by another plus a share of the whole is a chance bounded likewise. -/
theorem
  chance_le_add
    {Outcome : Type}
    [Fintype Outcome]
    [Nonempty Outcome]
    {event   : Outcome → Prop}
    {other   : Outcome → Prop}
    {share   : ℕ}
    {whole   : ℕ}
    (positive : 0 < whole)
    (counted  : (Finset.univ.filter event).card * whole ≤
      (Finset.univ.filter other).card * whole + share * Fintype.card Outcome)
  :
    chance event ≤ chance other + share / whole
  :=
    by
    have total : (0 : ℚ) < Fintype.card Outcome := by exact_mod_cast Fintype.card_pos
    have size : (0 : ℚ) < whole := by exact_mod_cast positive
    rw [chance, chance, div_add_div _ _ total.ne' size.ne', div_le_div_iff₀ total (mul_pos total size)]
    have cast :
        ((Finset.univ.filter event).card : ℚ) * whole
          ≤ (Finset.univ.filter other).card * whole + share * Fintype.card Outcome :=
      by
      exact_mod_cast counted
    nlinarith [mul_le_mul_of_nonneg_right cast total.le]

open scoped Classical in
/-- A smaller event has a smaller chance. -/
theorem
  chance_mono
    {Outcome : Type}
    [Fintype Outcome]
    {event   : Outcome → Prop}
    {other   : Outcome → Prop}
    (counted : (Finset.univ.filter event).card ≤ (Finset.univ.filter other).card)
  :
    chance event ≤ chance other
  :=
    div_le_div_of_nonneg_right (by exact_mod_cast counted) (Nat.cast_nonneg _)

open scoped Classical in
/-- An event implied by another has at least its chance. -/
theorem
  chance_le_of_imp
    {Outcome : Type}
    [Fintype Outcome]
    {event   : Outcome → Prop}
    {other   : Outcome → Prop}
    (implies : ∀ outcome, event outcome → other outcome)
  :
    chance event ≤ chance other
  :=
    chance_mono (Finset.card_le_card fun outcome member =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, implies outcome (Finset.mem_filter.mp member).2⟩)
