import Mathlib.Tactic.Ring
import Zk.Setup.Trusted

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]
  {setup  : Setup F G H Target}
  {hidden : F}

/-- At the hidden point, the quotient by `X - point` times `hidden - point` is the change in value. -/
private theorem
  quotient_eval
    (poly   : Polynomial F)
    (point  : F)
    (hidden : F)
  :
    (hidden - point) * (poly /ₘ (Polynomial.X - Polynomial.C point)).eval hidden = poly.eval hidden - poly.eval point
  :=
    by
    have divided := congrArg (Polynomial.eval hidden)
      (Polynomial.modByMonic_add_div poly (Polynomial.X - Polynomial.C point))
    simp only [
      Polynomial.modByMonic_X_sub_C_eq_C_eval,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_sub,
      Polynomial.eval_X,
      Polynomial.eval_C
    ] at divided
    rw [← divided]
    ring

/-- An honest reveal of a true value passes. -/
theorem
  Setup.Trusted.reveals
    (trusted : setup.Trusted hidden)
    (point   : F)
    (poly    : Polynomial F)
  :
    setup.Verify point (setup.commit poly) (poly.eval point) (setup.reveal point poly)
  :=
    by
    rw [
      trusted.verify_iff,
      Setup.reveal,
      trusted.commit_eq,
      trusted.commit_eq,
      smul_smul,
      quotient_eval,
      ← add_smul,
      add_sub_cancel,
      sub_self,
      map_zero,
      LinearMap.zero_apply
    ]

/-- An honest reveal seals the slope between the values at the hidden and the sampled point. -/
theorem
  Setup.Trusted.reveal_eq
    {point   : F}
    (trusted : setup.Trusted hidden)
    (apart   : point ≠ hidden)
    (poly    : Polynomial F)
  :
    setup.reveal point poly = ((poly.eval hidden - poly.eval point) / (hidden - point)) • setup.sealed 0
  :=
    by
    rw [
      Setup.reveal,
      trusted.commit_eq,
      ← quotient_eval,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr apart.symm)
    ]
