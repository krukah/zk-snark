import Zk.Blocks.Trusted
import Zk.Kzg

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- Mix the wire blocks with one vector and the mask blocks with the masks. -/
def
  bundleWith
    (blocks  : Circuit F gates wires → Blocks G H wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Four (Polynomial F))
  :
    G
  :=
    let mixed := fun label => (masks label).sum fun power weight => weight • (blocks circuit).mask label power
    ∑ index, secret index • (blocks circuit).wire index + mixed .a + mixed .b + mixed .c

/-- Peggy's bundle mixes only the private wires; Victor adds the public ones himself. -/
def
  bundleFrom
    (blocks  : Circuit F gates wires → Blocks G H wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (masks   : Four (Polynomial F))
  :
    G
  :=
    bundleWith blocks circuit (circuit.privates secret) masks

/-- Victor's check: the bundle, with the public values folded in, matches the three commits under the sealed weights. -/
def
  Tethered
    (setup   : Setup F G H Target)
    (blocks  : Circuit F gates wires → Blocks G H wires)
    (circuit : Circuit F gates wires)
    (commits : Four G)
    (bundled : G)
  :
    Prop
  :=
    setup.pairing (bundled + (blocks circuit).opened circuit) setup.paired =
      setup.pairing (commits .a) ((blocks circuit).weighted .a) +
      setup.pairing (commits .b) ((blocks circuit).weighted .b) +
      setup.pairing (commits .c) ((blocks circuit).weighted .c)

/-- Interpolation is linear, so a column of the circuit's output splits wire by wire. -/
theorem
  column_mulVec
    (points : Fin gates → F)
    (matrix : Matrix (Fin gates) (Fin wires) F)
    (secret : Fin wires → F)
    (hidden : F)
  :
    (column points (matrix.mulVec secret)).eval hidden =
      ∑ index, secret index * (column points fun gate => matrix gate index).eval hidden
  :=
    by
    have split :
        matrix.mulVec secret
          = ∑ index, secret index • fun gate => matrix gate index :=
      by
      funext gate
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [column, split, map_sum, Polynomial.eval_finsetSum]
    simp [column]

/-- Mixing sealed shifted powers with a polynomial's coefficients seals its value. -/
theorem
  sealed_mix
    (poly   : Polynomial F)
    (base   : G)
    (weight : F)
    (hidden : F)
    (factor : F)
  :
    (poly.sum fun power coeff => coeff • ((weight * hidden ^ power * factor) • base)) =
      (weight * poly.eval hidden * factor) • base
  :=
    by
    simp only [
      Polynomial.sum,
      smul_smul,
      ← Finset.sum_smul,
      Polynomial.eval_eq_sum,
      Finset.mul_sum,
      Finset.sum_mul
    ]
    exact congrArg (· • base) (Finset.sum_congr rfl fun power _ => by ring)
