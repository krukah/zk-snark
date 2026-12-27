import Zk.Circuit.Public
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

/-- Peggy never sees the public wires' blocks, so what she builds puts nothing on them. -/
def
  Algebraic.Private
    (built   : Algebraic F wires)
    (circuit : Circuit F gates wires)
  :
    Prop
  :=
    ∀ index, (circuit.stated index).isSome → built.wire index = 0

/-- What Peggy built with Victor's public share folded in, as Victor's check sees it. -/
def
  Algebraic.folded
    (built   : Algebraic F wires)
    (circuit : Circuit F gates wires)
  :
    Algebraic F wires
  :=
    { built with wire := built.wire + circuit.publics }
