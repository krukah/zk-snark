import Mathlib.Tactic.Module
import Zk.Kzg

variable
  {F      : Type}
  {G      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup Target]
  [Module F G]
  [Module F Target]

/-- The pairing loses nothing: it is zero only when an input is zero. -/
def
  Setup.Nondegenerate
    (setup : Setup F G Target)
  :
    Prop
  :=
    ∀ left right, setup.pairing left right = 0 → left = 0 ∨ right = 0

/-- Two passing reveals of different values give the sealed inverse of `hidden - point`. -/
theorem
  reduce
    {setup    : Setup F G Target}
    {hidden   : F}
    {point    : F}
    {commit   : G}
    {lower    : F}
    {upper    : F}
    {first    : G}
    {second   : G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.sealed 0 ≠ 0)
    (apart    : hidden ≠ point)
    (differ   : lower ≠ upper)
    (opened   : setup.Verify point commit lower first)
    (reopened : setup.Verify point commit upper second)
  :
    (upper - lower)⁻¹ • (first - second) = (hidden - point)⁻¹ • setup.sealed 0
  :=
    by
    let base := setup.sealed 0
    simp only [
      Setup.Verify,
      trusted 1,
      pow_one,
      ← sub_smul,
      map_sub,
      map_smul,
      LinearMap.sub_apply,
      LinearMap.smul_apply
    ] at opened reopened
    have paired :
        setup.pairing base ((hidden - point) • (first - second) - (upper - lower) • base)
          = 0 :=
      by
      simp only [
        map_sub,
        map_smul
      ]
      linear_combination (norm := module) reopened - opened
    have scaled := sub_eq_zero.mp ((separate _ _ paired).resolve_left nonzero)
    rw [
      ← inv_smul_smul₀ (sub_ne_zero.mpr apart) (first - second),
      scaled,
      smul_comm,
      inv_smul_smul₀ (sub_ne_zero.mpr differ.symm)
    ]
