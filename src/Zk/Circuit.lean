import Mathlib.Data.Matrix.Mul
import Style

/-- Public wiring: how much each wire feeds into each gate, and the values everyone knows. -/
structure
  Circuit
    (F     : Type)
    (gates : ℕ)
    (wires : ℕ)
  where
    left   : Matrix (Fin gates) (Fin wires) F
    right  : Matrix (Fin gates) (Fin wires) F
    output : Matrix (Fin gates) (Fin wires) F
    stated : Fin wires → Option F

/-- At each gate, the left input times the right input is the output. -/
def
  Circuit.Correct
    {F       : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Prop
  :=
    circuit.left.mulVec secret * circuit.right.mulVec secret = circuit.output.mulVec secret

/-- Each wire with a publicly stated value carries that value. -/
def
  Circuit.Matches
    {F       : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Prop
  :=
    ∀ wire value, circuit.stated wire = some value → secret wire = value

/-- The secret passes each gate and agrees with the public values. -/
def
  Circuit.Satisfied
    {F       : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Prop
  :=
    circuit.Correct secret ∧ circuit.Matches secret
