import Zk.Algebraic

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- A first-group element's discrete log, as a polynomial in the hidden point, for given weights. -/
noncomputable def
  Algebraic.value
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (weight  : Four F)
  :
    Polynomial F
  :=
    built.free + Polynomial.C (weight .a) * built.part points circuit .a +
      Polynomial.C (weight .b) * built.part points circuit .b + Polynomial.C (weight .c) * built.part points circuit .c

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
    balance : proof.scalars .a * proof.scalars .b - proof.scalars .c =
      proof.scalars .h * (vanishing points).eval point
    reveals : ∀ label weight,
      (proof.commits label).value points circuit weight - Polynomial.C (proof.scalars label) =
        (proof.reveals label).value points circuit weight * (Polynomial.X - Polynomial.C point)
    tether  : ∀ weight : Four F,
      (proof.bundled.folded circuit).value points circuit weight =
        Polynomial.C (weight .a) * (proof.commits .a).value points circuit weight +
          Polynomial.C (weight .b) * (proof.commits .b).value points circuit weight +
          Polynomial.C (weight .c) * (proof.commits .c).value points circuit weight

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
