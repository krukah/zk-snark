import Zk.Encode

variable
  {F      : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  {points : Fin gates → F}

/-- An interpolated column has degree at most the number of gates. -/
theorem
  column_degree
    (distinct : Function.Injective points)
    (values   : Fin gates → F)
  :
    (column points values).natDegree ≤ gates
  :=
    by
    have bound := (Lagrange.degree_interpolate_lt (s := Finset.univ) values distinct.injOn).le
    have capped := Polynomial.natDegree_le_of_degree_le bound
    rw [Finset.card_univ, Fintype.card_fin] at capped
    exact capped

/-- The vanishing polynomial has one root per gate. -/
theorem
  vanishing_degree
    (points : Fin gates → F)
  :
    (vanishing points).natDegree = gates
  :=
    by
    rw [
      vanishing,
      Polynomial.natDegree_prod_of_monic _ _ fun gate _ => Polynomial.monic_X_sub_C (points gate)
    ]
    simp

/-- A column with a linear mask has degree at most one more than the number of gates. -/
theorem
  masked_degree
    (distinct : Function.Injective points)
    (values   : Fin gates → F)
    {mask     : Polynomial F}
    (linear   : mask.natDegree ≤ 1)
  :
    (masked points values mask).natDegree ≤ gates + 1
  :=
    by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (column_degree distinct values).trans (Nat.le_succ gates)
    · refine (Polynomial.natDegree_mul_le).trans ?_
      rw [vanishing_degree]
      omega

/-- Dividing out the vanishing polynomial leaves degree at most two more than the number of gates. -/
theorem
  excess_degree
    {left   : Polynomial F}
    {right  : Polynomial F}
    {output : Polynomial F}
    (points : Fin gates → F)
    (lower  : left.natDegree ≤ gates + 1)
    (middle : right.natDegree ≤ gates + 1)
    (upper  : output.natDegree ≤ gates + 1)
  :
    ((left * right - output) /ₘ vanishing points).natDegree ≤ gates + 2
  :=
    by
    have monic : (vanishing points).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun gate _ => Polynomial.monic_X_sub_C (points gate)
    have excess :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_mul_le).trans (Nat.add_le_add lower middle)) (upper.trans (by omega)))
    rw [Polynomial.natDegree_divByMonic _ monic, vanishing_degree]
    omega

/-- With linear masks, every encoded polynomial has degree at most two more than the number of gates. -/
theorem
  encode_degree
    (distinct : Function.Injective points)
    (circuit  : Circuit F gates wires)
    (secret   : Fin wires → F)
    {masks    : Four (Polynomial F)}
    (linear   : ∀ label, (masks label).natDegree ≤ 1)
    (label    : Label)
  :
    (encode points circuit secret masks label).natDegree ≤ gates + 2
  :=
    by
    have left := masked_degree distinct (circuit.left.mulVec secret) (linear .a)
    have right := masked_degree distinct (circuit.right.mulVec secret) (linear .b)
    have output := masked_degree distinct (circuit.output.mulVec secret) (linear .c)
    cases label
    · exact left.trans (Nat.le_succ _)
    · exact right.trans (Nat.le_succ _)
    · exact output.trans (Nat.le_succ _)
    · exact excess_degree points left right output
