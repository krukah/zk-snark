import Zk.Encode
import Zk.Kzg
import Zk.Proof

variable
  {F     : Type}
  {G     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]
  [AddCommGroup G]
  [Module F G]

/-- A mask with two random coefficients: `first + second * X`. -/
noncomputable def
  linear
    (coefficients : F × F)
  :
    Polynomial F
  :=
    Polynomial.C coefficients.1 + Polynomial.C coefficients.2 * Polynomial.X

/-- The matrix whose column feeds each label; `h` has none, so it reuses the output. -/
def
  Circuit.feeds
    (circuit : Circuit F gates wires)
  :
    Label → Matrix (Fin gates) (Fin wires) F
  :=
    fun
      | .a => circuit.left
      | .b => circuit.right
      | .c => circuit.output
      | .h => circuit.output

/-- The unmasked column of each label. -/
noncomputable def
  columnOf
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (label   : Label)
  :
    Polynomial F
  :=
    column points ((circuit.feeds label).mulVec secret)

/-- Fill in the quotient's value from the other three, given the vanishing polynomial's value. -/
def
  completed
    (vanish : F)
    (values : Four F)
  :
    Four F
  :=
    fun
      | .h => (values .a * values .b - values .c) / vanish
      | label => values label

/-- The simulator: it gets random values and Victor's public share, never the secret, and uses the trapdoor. -/
noncomputable def
  simulate
    (base    : G)
    (hidden  : F)
    (weight  : Four F)
    (points  : Fin gates → F)
    (sample  : Circuit F gates wires → Four G → F)
    (circuit : Circuit F gates wires)
    (share   : G)
    (view    : Four F × Four F)
  :
    Proof F G G G
  :=
    let opened  := completed ((vanishing points).eval hidden) view.1
    let commits := fun label => opened label • base
    let sampled := sample circuit commits
    let scalars := completed ((vanishing points).eval sampled) view.2
    let reveals := fun label => ((opened label - scalars label) / (hidden - sampled)) • base
    let bundled := (weight .a * view.1 .a + weight .b * view.1 .b + weight .c * view.1 .c) • base - share
    { commits, scalars, reveals, bundled }
