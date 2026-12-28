import Mathlib.Tactic.LinearCombination
import Zk.Laws
import Zk.Setup.Trusted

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

/-- A commit is the polynomial's value at the hidden point, sealed. -/
theorem
  commit_eq
    {setup   : Setup F G H Target}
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
    rw [trusted.powers power, smul_smul]

/-- KZG obeys the second completeness law. -/
theorem
  kzg_reveals
    {setup   : Setup F G H Target}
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
      trusted.lifted,
      ← sub_smul,
      map_smul,
      LinearMap.smul_apply,
      smul_smul
    ]
    congr 1
    linear_combination -divided
