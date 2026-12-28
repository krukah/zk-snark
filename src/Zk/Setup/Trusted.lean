import Zk.Setup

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

/-- The sealed powers are the powers of `hidden`, and the lifted element is `hidden` times the paired one. -/
structure
  Setup.Trusted
    (setup  : Setup F G H Target)
    (hidden : F)
  :
    Prop
  where
    powers : ∀ power, setup.sealed power = hidden ^ power • setup.sealed 0
    lifted : setup.lifted = hidden • setup.paired

/-- A commit is the polynomial's value at the hidden point, sealed. -/
theorem
  Setup.Trusted.commit_eq
    (trusted : setup.Trusted hidden)
    (poly    : Polynomial F)
  :
    setup.commit poly = poly.eval hidden • setup.sealed 0
  :=
    by
    rw [
      Setup.commit,
      Polynomial.eval_eq_sum,
      Polynomial.sum,
      Polynomial.sum,
      Finset.sum_smul
    ]
    refine Finset.sum_congr rfl fun power _ => ?_
    rw [trusted.powers power, smul_smul]

/-- Victor's check, with the hidden point in the open: the pairing kills `commit - (value + (hidden - point) * reveal)`,
each sealed. -/
theorem
  Setup.Trusted.verify_iff
    {point   : F}
    {commit  : G}
    {value   : F}
    {reveal  : G}
    (trusted : setup.Trusted hidden)
  :
    setup.Verify point commit value reveal ↔
      setup.pairing (commit - (value • setup.sealed 0 + (hidden - point) • reveal)) setup.paired = 0
  :=
    by
    rw [
      Setup.Verify,
      trusted.lifted,
      ← sub_smul,
      map_smul,
      ← LinearMap.smul_apply,
      ← map_smul,
      ← sub_eq_zero,
      ← LinearMap.sub_apply,
      ← map_sub,
      sub_sub
    ]
