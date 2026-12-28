import Mathlib.Tactic.LinearCombination
import Zk.Carries
import Zk.Generic

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- Each of Victor's pairing checks holds as an identity in the weights and the hidden point. -/
structure
  Generic.Accepted
    (proof   : Generic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (point   : F)
  :
    Prop
  where
    balance : proof.scalars (.of .a) * proof.scalars (.of .b) - proof.scalars (.of .c) =
      proof.scalars .h * (vanishing points).eval point
    reveals : ∀ label weight,
      (proof.commits label).value points circuit weight - Polynomial.C (proof.scalars label) =
        (proof.reveals label).value points circuit weight * (Polynomial.X - Polynomial.C point)
    tether  : ∀ weight : Three F,
      (proof.bundled.folded circuit).value points circuit weight =
        ∑ port, Polynomial.C (weight port) * (proof.commits (.of port)).value points circuit weight

variable
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}
  {proof   : Generic F wires}
  {point   : F}

/-- With every weight zero, each reveal pins the committed polynomial's value at the sampled point. -/
private theorem
  Generic.Accepted.opened
    (accepted : proof.Accepted points circuit point)
    (label    : Label)
  :
    (proof.locked label).eval point = proof.scalars label
  :=
    by
    have opened := congrArg (Polynomial.eval point) (accepted.reveals label 0)
    simp only [
      Algebraic.value_zero,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_X,
      Polynomial.eval_C,
      sub_self,
      mul_zero
    ] at opened
    exact sub_eq_zero.mp opened

/-- Victor's scalar check makes the sampled point a root of the flaw. -/
theorem
  Generic.Accepted.root
    (accepted : proof.Accepted points circuit point)
  :
    (proof.flaw points).IsRoot point
  :=
    by
    simp only [
      Polynomial.IsRoot,
      Generic.flaw,
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      accepted.opened,
      accepted.balance,
      sub_self
    ]

/-- If `p = q + t r` scaled by `t` holds at `t = 1` and at one other nonzero `t`, then `r = 0` and `p = q`. -/
private theorem
  quadratic_free
    {left    : Polynomial F}
    {right   : Polynomial F}
    {square  : Polynomial F}
    {scale   : F}
    (nonzero : scale ≠ 0)
    (nonunit : scale ≠ 1)
    (scaled  : ∀ scale, Polynomial.C scale * left = Polynomial.C scale * (right + Polynomial.C scale * square))
  :
    left = right
  :=
    by
    have once := scaled 1
    have cancel := mul_left_cancel₀ (Polynomial.C_ne_zero.mpr nonzero) (scaled scale)
    simp only [map_one, one_mul] at once
    have factor : Polynomial.C (1 - scale) * square = 0 :=
      by
      rw [map_sub, map_one]
      linear_combination cancel - once
    have vanish := (mul_eq_zero.mp factor).resolve_left (Polynomial.C_ne_zero.mpr (sub_ne_zero.mpr nonunit.symm))
    rw [once, vanish, add_zero]

/-- One weight at a time, at two scales: each port's committed polynomial is the bundle's part. -/
private theorem
  Generic.Accepted.part
    {scale    : F}
    (accepted : proof.Accepted points circuit point)
    (nonzero  : scale ≠ 0)
    (nonunit  : scale ≠ 1)
    (port     : Port)
  :
    (proof.bundled.folded circuit).part points circuit port = proof.locked (.of port)
  :=
    by
    have free : (proof.bundled.folded circuit).free = 0 := by simpa [Algebraic.value_zero] using accepted.tether 0
    let square := (proof.commits (.of port)).part points circuit port
    refine quadratic_free (square := square) nonzero nonunit fun scale => ?_
    have tethered := accepted.tether (Pi.single port scale)
    rw [Finset.sum_eq_single port (fun other _ apart => by simp [apart]) (by simp)] at tethered
    simpa only [
      Generic.locked,
      Algebraic.value_single,
      free,
      zero_add,
      Pi.single_eq_same
    ] using tethered

/-- The committed polynomials carry the extracted witness. -/
theorem
  Generic.Accepted.carries
    {scale    : F}
    (accepted : proof.Accepted points circuit point)
    (distinct : Function.Injective points)
    (nonzero  : scale ≠ 0)
    (nonunit  : scale ≠ 1)
  :
    Carries points circuit proof.locked (proof.witness circuit)
  :=
    fun port gate => by rw [← accepted.part nonzero nonunit, Algebraic.part_gate distinct, Generic.witness]
