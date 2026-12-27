import Zk.Kzg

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

/-- Whoever knows the hidden point can open a commit to any value. -/
theorem
  forge
    {point   : F}
    (trusted : setup.Trusted hidden)
    (apart   : hidden ≠ point)
    (poly    : Polynomial F)
    (value   : F)
  :
    let gap := setup.commit poly - value • setup.sealed 0
    setup.Verify point (setup.commit poly) value ((hidden - point)⁻¹ • gap)
  :=
    by
    simp only [
      Setup.Verify,
      commit_eq trusted,
      trusted.lifted,
      ← sub_smul,
      map_smul,
      LinearMap.smul_apply,
      smul_smul
    ]
    congr 1
    rw [← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr apart), one_mul]
