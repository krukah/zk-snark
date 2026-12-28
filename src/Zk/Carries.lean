import Mathlib.Algebra.Polynomial.Eval.Defs
import Zk.Circuit
import Zk.Defect

variable
  {F      : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  {vanish : Polynomial F}
  {locked : Four (Polynomial F)}

/-- At each gate's point, each port's polynomial takes the value that one secret puts there. -/
def
  Carries
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (locked  : Four (Polynomial F))
    (secret  : Fin wires → F)
  :
    Prop
  :=
    ∀ port gate, (locked (.of port)).eval (points gate) = circuit.loads secret port gate

/-- With no defect, the one secret behind the ports' polynomials passes each gate. -/
theorem
  Carries.correct
    {points   : Fin gates → F}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (carries  : Carries points circuit locked secret)
    (vanishes : ∀ gate, vanish.eval (points gate) = 0)
    (flawless : defect vanish locked = 0)
  :
    circuit.Correct secret
  :=
    by
    funext gate
    have balance := congrArg (Polynomial.eval (points gate)) flawless
    simp only [
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_zero,
      vanishes,
      mul_zero,
      sub_zero,
      carries _ gate
    ] at balance
    exact sub_eq_zero.mp balance
