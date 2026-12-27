import Mathlib.Algebra.Polynomial.Eval.Defs
import Zk.Circuit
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

/-- Whatever `tether` accepts comes from one secret that agrees with the public values. -/
def
  Linking
    {F       : Type}
    {Commit  : Type}
    {Bundle  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (points  : Fin gates → F)
    (locked  : Commit → Polynomial F)
    (tether  : Circuit F gates wires → Four Commit → Bundle → Prop)
  :
    Prop
  :=
    ∀ circuit commits bundled, tether circuit commits bundled →
      ∃ secret, circuit.Matches secret ∧ Carries points circuit (commits.map locked) secret
