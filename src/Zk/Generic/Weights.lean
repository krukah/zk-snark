import Zk.Generic

variable
  {F       : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}

/-- With every weight zero, an element is its free part. -/
@[simp]
theorem
  value_zero
    (built : Algebraic F wires)
  :
    built.value points circuit 0 = built.free
  :=
    by
    simp [Algebraic.value]

/-- With one weight set, an element is its free part plus that label's part. -/
theorem
  value_single
    (built : Algebraic F wires)
    (label : Label)
    (plain : label ≠ .h)
    (scale : F)
  :
    built.value points circuit (Pi.single label scale) =
      built.free + Polynomial.C scale * built.part points circuit label
  :=
    by
    cases label <;> simp_all [Algebraic.value]

/-- If `p = q + t r` scaled by `t` holds at `t = 1` and at one other nonzero `t`, then `r = 0` and `p = q`. -/
theorem
  quadratic_free
    {left    : Polynomial F}
    {right   : Polynomial F}
    {square  : Polynomial F}
    {scale   : F}
    (nonzero : scale ≠ 0)
    (nonunit : scale ≠ 1)
    (once    : left = right + square)
    (scaled  : Polynomial.C scale * left = Polynomial.C scale * (right + Polynomial.C scale * square))
  :
    left = right
  :=
    by
    rw [once] at scaled ⊢
    have cancel := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr nonzero) scaled
    have factor : Polynomial.C (1 - scale) * square = 0 :=
      by
      rw [map_sub, map_one]
      linear_combination cancel
    have vanish := (mul_eq_zero.mp factor).resolve_left (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr nonunit.symm))
    rw [vanish, add_zero]
