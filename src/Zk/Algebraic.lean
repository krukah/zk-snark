import Zk.Encode
import Zk.Simulate

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- How an algebraic Peggy built her bundle from the published group elements. -/
structure
  Algebraic
    (F     : Type)
    (wires : ℕ)
    [Field F]
  where
    wire  : Fin wires → F
    masks : Four (Polynomial F)
    free  : Polynomial F

/-- What the bundle contributes along one label's weight, as a polynomial in the hidden point. -/
noncomputable def
  Algebraic.part
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (label   : Label)
  :
    Polynomial F
  :=
    ∑ index, Polynomial.C (built.wire index) * column points (fun gate => circuit.feeds label gate index) +
      built.masks label * vanishing points

/-- The tether holds as an identity in the hidden point and in every choice of the three weights. -/
def
  Algebraic.Symbolic
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (locked  : Four (Polynomial F))
  :
    Prop
  :=
    let part := built.part points circuit
    ∀ weight : Four F,
      Polynomial.C (weight .a) * part .a + Polynomial.C (weight .b) * part .b +
        Polynomial.C (weight .c) * part .c + built.free =
      Polynomial.C (weight .a) * locked .a + Polynomial.C (weight .b) * locked .b +
        Polynomial.C (weight .c) * locked .c

/-- Interpolation is linear, as polynomials. -/
theorem
  column_split
    (points : Fin gates → F)
    (matrix : Matrix (Fin gates) (Fin wires) F)
    (secret : Fin wires → F)
  :
    column points (matrix.mulVec secret) =
      ∑ index, Polynomial.C (secret index) * column points fun gate => matrix gate index
  :=
    by
    have split :
        matrix.mulVec secret
          = ∑ index, secret index • fun gate => matrix gate index :=
      by
      funext gate
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [column, split, map_sum]
    simp [column, Polynomial.smul_eq_C_mul]

/-- Each part is the column of the bundle's wire coefficients, masked. -/
theorem
  part_masked
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (label   : Label)
  :
    built.part points circuit label =
      masked points ((circuit.feeds label).mulVec built.wire) (built.masks label)
  :=
    by
    rw [Algebraic.part, masked, column_split]
