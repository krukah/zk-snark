import Zk.Encode

variable
  {F     : Type}
  {gates : ℕ}
  [Field F]

/-- Away from the gates, a constant mask can move the value at a point to any target. -/
theorem
  hides
    {points  : Fin gates → F}
    {point   : F}
    (outside : (vanishing points).eval point ≠ 0)
    (values  : Fin gates → F)
    (target  : F)
  :
    ∃ mask, (masked points values mask).eval point = target
  :=
    by
    let shift := (target - (column points values).eval point) / (vanishing points).eval point
    refine ⟨Polynomial.C shift, ?_⟩
    rw [
      masked,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_C,
      div_mul_cancel₀ _ outside,
      add_sub_cancel
    ]
