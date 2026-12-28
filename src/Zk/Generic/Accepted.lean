import Zk.Generic

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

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
