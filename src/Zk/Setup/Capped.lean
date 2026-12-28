import Zk.Setup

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
  Setup.commit_capped
    (setup   : Setup F G H Target)
    {cap     : ℕ}
    {poly    : Polynomial F}
    (bounded : poly.natDegree ≤ cap)
  :
    setup.commit poly = setup.commitUpTo cap poly
  :=
    Polynomial.sum_over_range' poly (fun power => zero_smul F (setup.sealed power)) (cap + 1) (by omega)

/-- For a polynomial within the cap, so is what its reveal commits to. -/
theorem
  Setup.reveal_capped
    (setup   : Setup F G H Target)
    {cap     : ℕ}
    {poly    : Polynomial F}
    (bounded : poly.natDegree ≤ cap)
    (point   : F)
  :
    setup.reveal point poly = setup.commitUpTo cap (poly /ₘ (Polynomial.X - Polynomial.C point))
  :=
    by
    refine setup.commit_capped (le_trans ?_ bounded)
    rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C point)]
    exact Nat.sub_le _ _
