import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Zk.Laws

variable
  {F      : Type}
  {G      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup Target]
  [Module F G]
  [Module F Target]

/-- What the setup publishes: sealed powers of a point nobody knows, and the pairing. -/
structure
  Setup
    (F      : Type)
    (G      : Type)
    (Target : Type)
    [Field F]
    [AddCommGroup G]
    [AddCommGroup Target]
    [Module F G]
    [Module F Target]
  where
    sealed  : ℕ → G
    pairing : G →ₗ[F] G →ₗ[F] Target

/-- The published powers really are the powers of `hidden`. -/
def
  Setup.Trusted
    (setup  : Setup F G Target)
    (hidden : F)
  :
    Prop
  :=
    ∀ power, setup.sealed power = hidden ^ power • setup.sealed 0

/-- Mix the sealed powers, using the coefficients as weights. -/
def
  Setup.commit
    (setup : Setup F G Target)
    (poly  : Polynomial F)
  :
    G
  :=
    poly.sum fun power weight => weight • setup.sealed power

/-- Commit to the quotient left after dividing by `X - point`. -/
noncomputable def
  Setup.reveal
    (setup : Setup F G Target)
    (point : F)
    (poly  : Polynomial F)
  :
    G
  :=
    setup.commit (poly /ₘ (Polynomial.X - Polynomial.C point))

/-- Test `poly - value = (X - point) * quotient` at the hidden point, inside the pairing. -/
def
  Setup.Verify
    (setup  : Setup F G Target)
    (point  : F)
    (commit : G)
    (value  : F)
    (reveal : G)
  :
    Prop
  :=
    setup.pairing (commit - value • setup.sealed 0) (setup.sealed 0) =
      setup.pairing (setup.sealed 1 - point • setup.sealed 0) reveal

/-- A commit is the polynomial's value at the hidden point, sealed. -/
theorem
  commit_eq
    {setup   : Setup F G Target}
    {hidden  : F}
    (trusted : setup.Trusted hidden)
    (poly    : Polynomial F)
  :
    setup.commit poly = poly.eval hidden • setup.sealed 0
  :=
    by
    rw [
      Setup.commit,
      Polynomial.eval_eq_sum,
      Polynomial.sum,
      Polynomial.sum,
      Finset.sum_smul
    ]
    refine Finset.sum_congr rfl fun power _ => ?_
    rw [trusted power, smul_smul]

/-- KZG obeys the second completeness law. -/
theorem
  kzg_reveals
    {setup   : Setup F G Target}
    {hidden  : F}
    (trusted : setup.Trusted hidden)
  :
    Reveals setup.commit setup.reveal setup.Verify
  :=
    by
    intro point poly
    have divided := Polynomial.modByMonic_add_div poly (Polynomial.X - Polynomial.C point)
    replace divided := congrArg (Polynomial.eval hidden) divided
    simp only [
      Polynomial.modByMonic_X_sub_C_eq_C_eval,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Polynomial.eval_sub,
      Polynomial.eval_X,
      Polynomial.eval_C
    ] at divided
    simp only [
      Setup.Verify,
      Setup.reveal,
      commit_eq trusted,
      trusted 1,
      pow_one,
      ← sub_smul,
      map_smul,
      LinearMap.smul_apply,
      smul_smul
    ]
    congr 1
    linear_combination -divided
