import Zk.Chance

variable
  {Outcome : Type}
  {Image   : Type}
  [Fintype Outcome]
  [Fintype Image]

/-- Two maps that agree off a bad set, up to a relabelling, give each event the same chance within the bad set's. -/
theorem
  chance_near
    {Output : Type}
    {good   : Outcome → Prop}
    (move   : Outcome ≃ Image)
    (real   : Outcome → Output)
    (fake   : Image → Output)
    (agree  : ∀ outcome, good outcome → real outcome = fake (move outcome))
    (event  : Output → Prop)
  :
    |chance (fun outcome => event (real outcome)) - chance (fun image => event (fake image))| ≤
      chance fun outcome => ¬ good outcome
  :=
    by
    have within :
        ∀ left right : Outcome → Prop,
          (∀ outcome, good outcome → left outcome → right outcome) →
            chance left ≤ chance right + chance fun outcome => ¬ good outcome :=
      fun left right follows =>
        (chance_mono fun outcome held =>
          (em (good outcome)).imp (fun fine => follows outcome fine held) id).trans (chance_or_le _ _)
    rw [← chance_equiv move, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    exact ⟨within _ _ fun outcome fine held => agree outcome fine ▸ held,
      within _ _ fun outcome fine held => (agree outcome fine).symm ▸ held⟩
