import Zk.Algebraic
import Zk.Defect

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- Everything an algebraic Peggy sends: each group element as a mix of the first group's published elements. -/
structure
  Generic
    (F     : Type)
    (wires : ℕ)
    [Field F]
  where
    commits : Four (Algebraic F wires)
    scalars : Four F
    reveals : Four (Algebraic F wires)
    bundled : Algebraic F wires

/-- The polynomials the commits hold once every weight is zero. -/
def
  Generic.locked
    (proof : Generic F wires)
  :
    Four (Polynomial F)
  :=
    fun label => (proof.commits label).free

/-- How far the locked polynomials are from the circuit's identity. -/
noncomputable def
  Generic.flaw
    (proof  : Generic F wires)
    (points : Fin gates → F)
  :
    Polynomial F
  :=
    defect (vanishing points) proof.locked

/-- The secret the extractor reads off an algebraic proof: the bundle's wire coefficients, plus the public values. -/
def
  Generic.witness
    (proof   : Generic F wires)
    (circuit : Circuit F gates wires)
  :
    Fin wires → F
  :=
    (proof.bundled.folded circuit).wire
