import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Prod
import Style

variable
  {F : Type}
  [Field F]

/-- Scale by a nonzero slope, then shift: a bijection of the field. -/
def
  affine
    (slope   : F)
    (shift   : F)
    (nonzero : slope ≠ 0)
  :
    F ≃ F
  where
    toFun value     := shift + slope * value
    invFun value    := (value - shift) / slope
    left_inv value  :=
      by
      field_simp
      ring
    right_inv value :=
      by
      field_simp
      ring

@[simp]
theorem
  affine_apply
    (slope   : F)
    (shift   : F)
    (nonzero : slope ≠ 0)
    (value   : F)
  :
    affine slope shift nonzero value = shift + slope * value
  :=
    rfl

/-- Change the first coordinate by a bijection that may depend on the second. -/
def
  shear
    {First  : Type}
    {Image  : Type}
    {Second : Type}
    (change : Second → First ≃ Image)
  :
    First × Second ≃ Image × Second
  :=
    (Equiv.prodComm First Second).trans ((Equiv.prodShear (Equiv.refl Second) change).trans (Equiv.prodComm _ _))

@[simp]
theorem
  shear_apply
    {First  : Type}
    {Image  : Type}
    {Second : Type}
    (change : Second → First ≃ Image)
    (pair   : First × Second)
  :
    shear change pair = (change pair.2 pair.1, pair.2)
  :=
    rfl
