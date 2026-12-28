import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Density
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Style

variable
  {Outcome : Type}
  {Image   : Type}
  [Fintype Outcome]
  [Fintype Image]

open scoped Classical in
/-- The chance of an event when the outcome is drawn uniformly. -/
noncomputable def
  chance
    (event : Outcome → Prop)
  :
    ℚ
  :=
    (Finset.univ.filter event).dens

/-- An event implied by another has at least its chance. -/
theorem
  chance_mono
    {event   : Outcome → Prop}
    {other   : Outcome → Prop}
    (implies : ∀ outcome, event outcome → other outcome)
  :
    chance event ≤ chance other
  :=
    by
    classical
    exact NNRat.cast_le.mpr (Finset.dens_le_dens (Finset.monotone_filter_right _ fun outcome _ => implies outcome))

/-- One of two events happens with at most the sum of their chances. -/
theorem
  chance_or_le
    (event : Outcome → Prop)
    (other : Outcome → Prop)
  :
    chance (fun outcome => event outcome ∨ other outcome) ≤ chance event + chance other
  :=
    by
    classical
    unfold chance
    norm_cast
    refine (Finset.dens_le_dens fun outcome held => ?_).trans (Finset.dens_union_le _ _)
    simpa using held

/-- One of `N` events happens with at most `N` times a bound on each. -/
theorem
  chance_exists_le
    {bound : ℚ}
    (N     : ℕ)
    (event : Fin N → Outcome → Prop)
    (each  : ∀ index, chance (event index) ≤ bound)
  :
    chance (fun outcome => ∃ index, event index outcome) ≤ N * bound
  :=
    by
    induction N with
    | zero => simp [chance]
    | succ N rest =>
      have split := chance_or_le (event 0) fun outcome => ∃ index : Fin N, event index.succ outcome
      have tail := rest (fun index => event index.succ) fun index => each index.succ
      simp only [Fin.exists_fin_succ]
      push_cast
      linarith [each 0]

/-- Relabelling the outcomes changes no chance. -/
theorem
  chance_equiv
    (move  : Outcome ≃ Image)
    (event : Image → Prop)
  :
    chance (fun outcome => event (move outcome)) = chance event
  :=
    by
    classical
    rw [
      chance,
      chance,
      ← Finset.dens_map_equiv move,
      Finset.map_filter,
      Finset.map_univ_equiv
    ]
    simp

open scoped Classical in
/-- An event's chance is its share of the outcomes. -/
private theorem
  chance_mul_card
    (event : Outcome → Prop)
  :
    chance event * Fintype.card Outcome = (Finset.univ.filter event).card
  :=
    by
    rw [chance]
    exact_mod_cast Finset.dens_mul_card _

/-- A bound on an event's chance for each second coordinate bounds its chance over pairs. -/
theorem
  chance_prod_le
    [Nonempty Image]
    {bound : ℚ}
    (event : Outcome × Image → Prop)
    (each  : ∀ second, chance (fun first => event (first, second)) ≤ bound)
  :
    chance event ≤ bound
  :=
    by
    classical
    have positive := (NNRat.cast_nonneg _).trans (each (Classical.arbitrary Image))
    rw [chance, Finset.nnratCast_dens]
    refine div_le_of_le_mul₀ (Nat.cast_nonneg _) positive ?_
    calc
      _ = ∑ second : Image, chance (fun first => event (first, second)) * Fintype.card Outcome :=
        by
        simp only [chance_mul_card, Finset.card_filter]
        rw [Fintype.sum_prod_type_right]
        push_cast
        rfl
      _ ≤ ∑ _second : Image, bound * Fintype.card Outcome :=
        Finset.sum_le_sum fun second _ => mul_le_mul_of_nonneg_right (each second) (Nat.cast_nonneg _)
      _ = bound * Fintype.card (Outcome × Image) :=
        by
        simp
        ring
