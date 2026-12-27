import Zk.Kzg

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

/-- A commit that reads only the first `cap + 1` sealed powers. -/
def
  Setup.commitUpTo
    (setup : Setup F G H Target)
    (cap   : ℕ)
    (poly  : Polynomial F)
  :
    G
  :=
    ∑ power ∈ Finset.range (cap + 1), poly.coeff power • setup.sealed power

/-- For a polynomial within the cap, the capped commit is the full commit. -/
theorem
  commitUpTo_eq
    {setup   : Setup F G H Target}
    {cap     : ℕ}
    {poly    : Polynomial F}
    (bounded : poly.natDegree ≤ cap)
  :
    setup.commitUpTo cap poly = setup.commit poly
  :=
    by
    rw [Setup.commitUpTo, Setup.commit]
    let mix := fun (power : ℕ) (weight : F) => weight • setup.sealed power
    exact (Polynomial.sum_over_range' poly (f := mix) (fun power => zero_smul F (setup.sealed power)) (cap + 1)
      (by omega)).symm

/-- A reveal's quotient stays within the cap of the polynomial it divides. -/
theorem
  quotient_degree
    (poly  : Polynomial F)
    (point : F)
  :
    (poly /ₘ (Polynomial.X - Polynomial.C point)).natDegree ≤ poly.natDegree
  :=
    by
    rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C point)]
    omega
