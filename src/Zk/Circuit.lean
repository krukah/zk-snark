import Mathlib.Data.Matrix.Mul
import Zk.Port

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}

/-- Public wiring: how much each wire feeds into each port of each gate, and the values everyone knows. -/
structure
  Circuit
    (F     : Type)
    (gates : ℕ)
    (wires : ℕ)
  where
    feeds  : Three (Matrix (Fin gates) (Fin wires) F)
    stated : Fin wires → Option F

/-- What a secret puts on each port of each gate. -/
def
  Circuit.loads
    [Field F]
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Three (Fin gates → F)
  :=
    fun port => (circuit.feeds port).mulVec secret

/-- At each gate, the left input times the right input is the output. -/
def
  Circuit.Correct
    [Field F]
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Prop
  :=
    circuit.loads secret .a * circuit.loads secret .b = circuit.loads secret .c

/-- Each wire with a publicly stated value carries that value. -/
def
  Circuit.Matches
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Prop
  :=
    ∀ wire value, circuit.stated wire = some value → secret wire = value

/-- The secret passes each gate and agrees with the public values. -/
def
  Circuit.Satisfied
    [Field F]
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
  :
    Prop
  :=
    circuit.Correct secret ∧ circuit.Matches secret
