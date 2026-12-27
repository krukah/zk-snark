import Zk.Carries
import Zk.Generic.Accepted
import Zk.Generic.Weights

variable
  {F        : Type}
  {gates    : ℕ}
  {wires    : ℕ}
  [Field F]
  {points   : Fin gates → F}
  {circuit  : Circuit F gates wires}
  {proof    : Generic F wires}
  {point    : F}

/-- With every weight zero, each reveal pins the committed polynomial's value at the sampled point. -/
theorem
  Generic.Accepted.opened
    (accepted : proof.Accepted points circuit point)
    (label    : Label)
  :
    (proof.locked label).eval point = proof.scalars label
  :=
    by
    have opened := congrArg (Polynomial.eval point) (accepted.reveals label 0)
    simp only [
      value_zero,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_X,
      Polynomial.eval_C,
      sub_self,
      mul_zero
    ] at opened
    exact sub_eq_zero.mp opened

/-- Victor's scalar check makes the sampled point a root of the defect. -/
theorem
  Generic.Accepted.root
    (accepted : proof.Accepted points circuit point)
  :
    (proof.flaw points).eval point = 0
  :=
    by
    simp only [
      Generic.flaw,
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      accepted.opened,
      accepted.balance,
      sub_self
    ]

/-- With every weight zero, the tether leaves no free part in the bundle. -/
theorem
  Generic.Accepted.free
    (accepted : proof.Accepted points circuit point)
  :
    (proof.bundled.folded circuit).free = 0
  :=
    by
    simpa using accepted.tether 0

/-- One weight at a time, at two scales: each committed polynomial is the bundle's part. -/
theorem
  Generic.Accepted.part
    {scale    : F}
    (accepted : proof.Accepted points circuit point)
    (nonzero  : scale ≠ 0)
    (nonunit  : scale ≠ 1)
    (label    : Label)
    (plain    : label ≠ .h)
  :
    (proof.bundled.folded circuit).part points circuit label = proof.locked label
  :=
    by
    have tethered := fun scale : F => accepted.tether (Pi.single label scale)
    simp only [value_single _ label plain, accepted.free, zero_add] at tethered
    have once := tethered 1
    have twice := tethered scale
    cases label
    case h => exact absurd rfl plain
    all_goals
      simp only [
        Pi.single_apply,
        reduceCtorEq,
        ite_true,
        ite_false,
        map_zero,
        map_one,
        zero_mul,
        one_mul,
        add_zero,
        zero_add
      ] at once twice
      exact quadratic_free nonzero nonunit once twice
