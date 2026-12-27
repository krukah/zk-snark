import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Zk.Simulate.Oracle

open scoped Classical in
/-- Two maps that agree off a bad set put an event's count within the bad set's size of each other. -/
theorem
  shifted_card
    {Source : Type}
    {Image  : Type}
    {Output : Type}
    [Fintype Source]
    [Fintype Image]
    (shift  : Source ≃ Image)
    (real   : Source → Output)
    (fake   : Image → Output)
    (good   : Source → Prop)
    (agree  : ∀ source, good source → real source = fake (shift source))
    (event  : Output → Prop)
  :
    (Finset.univ.filter fun source => event (real source)).card ≤
        (Finset.univ.filter fun image => event (fake image)).card +
          (Finset.univ.filter fun source => ¬ good source).card ∧
      (Finset.univ.filter fun image => event (fake image)).card ≤
        (Finset.univ.filter fun source => event (real source)).card +
          (Finset.univ.filter fun source => ¬ good source).card
  :=
    by
    have moved :
        (Finset.univ.filter fun image => event (fake image)).card
          = (Finset.univ.filter fun source => event (fake (shift source))).card :=
      Finset.card_equiv shift.symm fun image => by simp
    rw [moved]
    constructor
    all_goals
      refine (Finset.card_le_card fun source member => ?_).trans (Finset.card_union_le _ _)
      by_cases fine : good source
      · simp_all
      · simp [fine]

open scoped Classical in
/-- Counting pairs is summing counts over the first coordinate. -/
theorem
  pairs_card
    {First  : Type}
    {Second : Type}
    [Fintype First]
    [Fintype Second]
    (holds  : First → Second → Prop)
  :
    (Finset.univ.filter fun pair : First × Second => holds pair.1 pair.2).card =
      ∑ first, (Finset.univ.filter fun second => holds first second).card
  :=
    by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    simp only [Finset.card_filter]

open scoped Classical in
/-- For one query, few tables answer it with a blocked point. -/
theorem
  unclear_one
    {F       : Type}
    {Query   : Type}
    {gates   : ℕ}
    [Field F]
    [Fintype F]
    [Fintype Query]
    [DecidableEq Query]
    (hidden  : F)
    (points  : Fin gates → F)
    (query   : Query)
  :
    (Finset.univ.filter fun table : Query → F => ¬ Clear hidden points (table query)).card * Fintype.card F ≤
      (gates + 1) * Fintype.card (Query → F)
  :=
    calc
      _ ≤ (Finset.univ.filter fun table : Query → F => table query ∈ blocked hidden points).card *
            Fintype.card F :=
        Nat.mul_le_mul_right _ (Finset.card_le_card fun table member => by
          simpa using blocked_of_unclear (Finset.mem_filter.mp member).2)
      _ = (blocked hidden points).card * Fintype.card (Query → F) := landing_card _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (blocked_card hidden points)

open scoped Classical in
/-- Over all tables, the queries that land on a blocked point are few. -/
theorem
  unclear_card
    {F       : Type}
    {Query   : Type}
    {Source  : Type}
    {gates   : ℕ}
    [Field F]
    [Fintype F]
    [Fintype Query]
    [DecidableEq Query]
    [Fintype Source]
    (hidden  : F)
    (points  : Fin gates → F)
    (query   : Source → Query)
  :
    (∑ table : Query → F, (Finset.univ.filter fun source => ¬ Clear hidden points (table (query source))).card) *
        Fintype.card F ≤
      Fintype.card Source * ((gates + 1) * Fintype.card (Query → F))
  :=
    calc
      _ = ∑ source : Source,
            (Finset.univ.filter fun table : Query → F => ¬ Clear hidden points (table (query source))).card *
              Fintype.card F :=
        by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm, Finset.sum_mul]
      _ ≤ ∑ _source : Source, (gates + 1) * Fintype.card (Query → F) :=
        Finset.sum_le_sum fun source _ => unclear_one hidden points (query source)
      _ = _ := by simp
