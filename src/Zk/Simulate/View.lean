import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.FieldSimp
import Zk.Port
import Zk.Simulate.Clear

variable
  {F      : Type}
  {gates  : ℕ}
  [Field F]
  {hidden : F}
  {points : Fin gates → F}

/-- Scale by a nonzero slope, then shift: a bijection of the field. -/
private def
  affine
    (slope : Fˣ)
    (shift : F)
  :
    F ≃ F
  :=
    slope.mulLeft.trans (Equiv.addLeft shift)

open scoped Classical in
/-- A number as a slope, with one in place of zero. -/
private noncomputable def
  slopeOf
    (value : F)
  :
    Fˣ
  :=
    if nonzero : value ≠ 0 then Units.mk0 value nonzero else 1

/-- At a clear point, the second step's slope is the real one. -/
private theorem
  Clear.slope
    {point : F}
    (clear : Clear hidden points point)
  :
    (slopeOf ((pitfalls hidden points).eval point) : F) = (point - hidden) * (vanishing points).eval point
  :=
    by
    rw [slopeOf, dite_eq_left (id clear : (pitfalls hidden points).eval point ≠ 0), Units.val_mk0, pitfalls]
    simp only [
      Polynomial.eval_mul,
      Polynomial.eval_sub,
      Polynomial.eval_X,
      Polynomial.eval_C
    ]

/-- For any `values`, the masks' coefficients and what they open are one to one: first the masked columns' values at the
hidden point, then their values at the point sampled from those. -/
noncomputable def
  view
    (values  : Three (Fin gates → F))
    (sample  : Three F → F)
    (outside : (vanishing points).eval hidden ≠ 0)
  :
    Three (F × F) ≃ Three F × Three F
  :=
    let vanish := fun point => (vanishing points).eval point
    let plain := fun port point => (column points (values port)).eval point
    let first := fun port => (Equiv.prodComm F F).trans ((Equiv.prodShear (Equiv.refl F) fun second =>
      affine (Units.mk0 _ outside) (plain port hidden + second * hidden * vanish hidden)).trans (Equiv.prodComm F F))
    let second := fun opened port =>
      let point := sample opened
      affine (slopeOf ((pitfalls hidden points).eval point))
        (plain port point + (opened port - plain port hidden) / vanish hidden * vanish point)
    ((Equiv.piCongrRight first).trans (Equiv.arrowProdEquivProdArrow _ _ _)).trans
      (Equiv.prodShear (Equiv.refl _) fun opened => Equiv.piCongrRight (second opened))

/-- A linearly masked column, evaluated. -/
private theorem
  masked_linear
    (values : Fin gates → F)
    (mask   : F × F)
    (point  : F)
  :
    (masked points values (linear mask)).eval point =
      (column points values).eval point + (mask.1 + mask.2 * point) * (vanishing points).eval point
  :=
    by
    simp only [
      masked,
      linear,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_C,
      Polynomial.eval_X
    ]

/-- The first half of the view is the masked values at the hidden point. -/
theorem
  view_hidden
    (values  : Three (Fin gates → F))
    (sample  : Three F → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (masks   : Three (F × F))
    (port    : Port)
  :
    (view values sample outside masks).1 port = (masked points (values port) (linear (masks port))).eval hidden
  :=
    by
    rw [masked_linear]
    change _ + (masks port).2 * hidden * _ + (vanishing points).eval hidden * (masks port).1 = _
    ring

/-- The second half of the view, spelled out. -/
private theorem
  view_snd
    (values  : Three (Fin gates → F))
    (sample  : Three F → F)
    (outside : (vanishing points).eval hidden ≠ 0)
    (masks   : Three (F × F))
    (port    : Port)
  :
    let opened := (view values sample outside masks).1
    let point := sample opened
    (view values sample outside masks).2 port =
      (column points (values port)).eval point +
        (opened port - (column points (values port)).eval hidden) / (vanishing points).eval hidden *
          (vanishing points).eval point +
        slopeOf ((pitfalls hidden points).eval point) * (masks port).2
  :=
    rfl

/-- At a clear point, the second half of the view is the masked values at the sampled point. -/
theorem
  view_sampled
    {values  : Three (Fin gates → F)}
    {sample  : Three F → F}
    {outside : (vanishing points).eval hidden ≠ 0}
    {masks   : Three (F × F)}
    (clear   : Clear hidden points (sample (view values sample outside masks).1))
    (port    : Port)
  :
    (view values sample outside masks).2 port =
      (masked points (values port) (linear (masks port))).eval (sample (view values sample outside masks).1)
  :=
    by
    rw [
      view_snd,
      clear.slope,
      view_hidden,
      masked_linear,
      masked_linear
    ]
    field_simp
    ring
