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

/-- Whoever knows the hidden point can open any commit to any value. -/
theorem
  Setup.Trusted.forge
    {point   : F}
    (trusted : setup.Trusted hidden)
    (apart   : hidden ≠ point)
    (commit  : G)
    (value   : F)
  :
    setup.Verify point commit value ((hidden - point)⁻¹ • (commit - value • setup.sealed 0))
  :=
    by
    rw [
      trusted.verify_iff,
      smul_inv_smul₀ (sub_ne_zero.mpr apart),
      add_sub_cancel,
      sub_self,
      map_zero,
      LinearMap.zero_apply
    ]
