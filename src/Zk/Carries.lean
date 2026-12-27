import Mathlib.Algebra.Polynomial.Eval.Defs
import Zk.Circuit
import Zk.Defect
import Zk.Four

/-- At each gate's point, `a`, `b`, `c` take the inputs and output that one secret gives. -/
def
  Carries
    {F       : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (locked  : Four (Polynomial F))
    (secret  : Fin wires → F)
  :
    Prop
  :=
    ∀ gate,
      (locked .a).eval (points gate) = circuit.left.mulVec secret gate ∧
      (locked .b).eval (points gate) = circuit.right.mulVec secret gate ∧
      (locked .c).eval (points gate) = circuit.output.mulVec secret gate

/-- With no defect, the one secret behind `a`, `b`, `c` passes each gate. -/
theorem
  correct_of_defect
    {F        : Type}
    {gates    : ℕ}
    {wires    : ℕ}
    [Field F]
    {points   : Fin gates → F}
    {circuit  : Circuit F gates wires}
    {vanish   : Polynomial F}
    {locked   : Four (Polynomial F)}
    {secret   : Fin wires → F}
    (vanishes : ∀ gate, vanish.eval (points gate) = 0)
    (carries  : Carries points circuit locked secret)
    (flawless : defect vanish locked = 0)
  :
    circuit.Correct secret
  :=
    by
    funext gate
    obtain ⟨left, right, output⟩ := carries gate
    have balance := congrArg (Polynomial.eval (points gate)) flawless
    simp only [
      defect,
      Polynomial.eval_sub,
      Polynomial.eval_mul,
      Polynomial.eval_zero,
      vanishes,
      mul_zero,
      sub_zero,
      left,
      right,
      output
    ] at balance
    exact sub_eq_zero.mp balance
