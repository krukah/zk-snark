import Mathlib.LinearAlgebra.Lagrange
import Style

variable
  {F      : Type}
  {gates  : ℕ}
  [Field F]
  {points : Fin gates → F}

/-- The polynomial through each gate's value, at that gate's point. -/
noncomputable def
  column
    (points : Fin gates → F)
    (values : Fin gates → F)
  :
    Polynomial F
  :=
    Lagrange.interpolate Finset.univ points values

/-- Zero at every gate's point, and nowhere else. -/
noncomputable abbrev
  vanishing
    (points : Fin gates → F)
  :
    Polynomial F
  :=
    Lagrange.nodal Finset.univ points

/-- A column, plus a random multiple of the vanishing polynomial. -/
noncomputable def
  masked
    (points : Fin gates → F)
    (values : Fin gates → F)
    (mask   : Polynomial F)
  :
    Polynomial F
  :=
    column points values + mask * vanishing points

/-- A mask with two random coefficients: `first + second * X`. -/
noncomputable def
  linear
    (coefficients : F × F)
  :
    Polynomial F
  :=
    Polynomial.C coefficients.1 + Polynomial.C coefficients.2 * Polynomial.X

/-- A mask never changes the value at a gate's point. -/
theorem
  masked_gate
    (distinct : Function.Injective points)
    (values   : Fin gates → F)
    (mask     : Polynomial F)
    (gate     : Fin gates)
  :
    (masked points values mask).eval (points gate) = values gate
  :=
    by
    rw [
      masked,
      Polynomial.eval_add,
      Polynomial.eval_mul,
      Lagrange.eval_nodal_at_node (Finset.mem_univ gate),
      mul_zero,
      add_zero,
      column,
      Lagrange.eval_interpolate_at_node _ distinct.injOn (Finset.mem_univ gate)
    ]

/-- Interpolation is linear: a column of the circuit's loads splits wire by wire. -/
theorem
  masked_mulVec
    {wires  : ℕ}
    (points : Fin gates → F)
    (matrix : Matrix (Fin gates) (Fin wires) F)
    (secret : Fin wires → F)
    (mask   : Polynomial F)
  :
    masked points (matrix.mulVec secret) mask =
      ∑ index, Polynomial.C (secret index) * column points (fun gate => matrix gate index) + mask * vanishing points
  :=
    by
    have split :
        matrix.mulVec secret
          = ∑ index, secret index • fun gate => matrix gate index :=
      by
      funext gate
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [
      masked,
      column,
      split,
      map_sum
    ]
    simp [column, Polynomial.smul_eq_C_mul]

/-- A column with a linear mask has degree at most one more than the number of gates. -/
theorem
  masked_degree
    (distinct : Function.Injective points)
    (values   : Fin gates → F)
    {mask     : Polynomial F}
    (short    : mask.natDegree ≤ 1)
  :
    (masked points values mask).natDegree ≤ gates + 1
  :=
    by
    have bound := (Lagrange.degree_interpolate_lt (s := Finset.univ) values distinct.injOn).le
    have capped := Polynomial.natDegree_le_of_degree_le bound
    have product := Polynomial.natDegree_mul_le (p := mask) (q := vanishing points)
    simp only [Finset.card_univ, Fintype.card_fin, Lagrange.natDegree_nodal] at capped product
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (capped.trans (by omega)) (product.trans (by omega)))
