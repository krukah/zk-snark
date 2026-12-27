import Zk.Encode.Identity
import Zk.Kzg

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- An honest reveal seals the slope between the values at the hidden and the sampled point. -/
theorem
  reveal_value
    {setup   : Setup F G H Target}
    {hidden  : F}
    {point   : F}
    (trusted : setup.Trusted hidden)
    (apart   : point ≠ hidden)
    (poly    : Polynomial F)
  :
    setup.reveal point poly = ((poly.eval hidden - poly.eval point) / (hidden - point)) • setup.sealed 0
  :=
    by
    have divided := Polynomial.modByMonic_add_div poly (Polynomial.X - Polynomial.C point)
    replace divided := congrArg (Polynomial.eval hidden) divided
    simp only [
      Polynomial.modByMonic_X_sub_C_eq_C_eval,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_sub,
      Polynomial.eval_X,
      Polynomial.eval_C
    ] at divided
    rw [Setup.reveal, commit_eq trusted]
    refine congrArg (fun scalar : F => scalar • setup.sealed 0) (eq_div_of_mul_eq (sub_ne_zero.mpr apart.symm) ?_)
    rw [← divided]
    ring

/-- Where the vanishing polynomial is nonzero, the quotient's value follows from the other three. -/
theorem
  quotient_value
    {points   : Fin gates → F}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    {masks    : Four (Polynomial F)}
    {point    : F}
    (distinct : Function.Injective points)
    (correct  : circuit.Satisfied secret)
    (outside  : (vanishing points).eval point ≠ 0)
  :
    let encoded := encode points circuit secret masks
    (encoded .h).eval point =
      ((encoded .a).eval point * (encoded .b).eval point - (encoded .c).eval point) / (vanishing points).eval point
  :=
    by
    have identity := congrArg (Polynomial.eval point) (encode_encodes distinct circuit secret masks correct)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul] at identity
    exact (eq_div_of_mul_eq outside identity.symm)
