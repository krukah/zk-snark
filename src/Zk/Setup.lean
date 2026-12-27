import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.BilinearMap
import Style

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- What the setup publishes: sealed powers of a point nobody knows, and the pairing. -/
structure
  Setup
    (F      : Type)
    (G      : Type)
    (H      : Type)
    (Target : Type)
    [Field F]
    [AddCommGroup G]
    [AddCommGroup H]
    [AddCommGroup Target]
    [Module F G]
    [Module F H]
    [Module F Target]
  where
    sealed  : ℕ → G
    paired  : H
    lifted  : H
    pairing : G →ₗ[F] H →ₗ[F] Target

/-- Mix the sealed powers, using the coefficients as weights. -/
def
  Setup.commit
    (setup : Setup F G H Target)
    (poly  : Polynomial F)
  :
    G
  :=
    poly.sum fun power weight => weight • setup.sealed power

/-- Commit to the quotient left after dividing by `X - point`. -/
noncomputable def
  Setup.reveal
    (setup : Setup F G H Target)
    (point : F)
    (poly  : Polynomial F)
  :
    G
  :=
    setup.commit (poly /ₘ (Polynomial.X - Polynomial.C point))

/-- Test `poly - value = (X - point) * quotient` at the hidden point, inside the pairing. -/
def
  Setup.Verify
    (setup  : Setup F G H Target)
    (point  : F)
    (commit : G)
    (value  : F)
    (reveal : G)
  :
    Prop
  :=
    setup.pairing (commit - value • setup.sealed 0) setup.paired =
      setup.pairing reveal (setup.lifted - point • setup.paired)
