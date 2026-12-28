import Zk.Circuit.Public
import Zk.Masked

variable
  {F     : Type}
  {gates : ℕ}
  {wires : ℕ}
  [Field F]

/-- How an algebraic Peggy built a group element from the published ones: the private wire blocks, the mask blocks, and
the sealed powers. -/
structure
  Algebraic
    (F     : Type)
    (wires : ℕ)
    [Field F]
  where
    wire  : Fin wires → F
    masks : Three (Polynomial F)
    free  : Polynomial F

/-- What the element contributes along one port's weight, as a polynomial in the hidden point. -/
noncomputable def
  Algebraic.part
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (port    : Port)
  :
    Polynomial F
  :=
    ∑ index, Polynomial.C (built.wire index) * column points (fun gate => circuit.feeds port gate index) +
      built.masks port * vanishing points

/-- The element's discrete log, as a polynomial in the hidden point, for given weights. -/
noncomputable def
  Algebraic.value
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (weight  : Three F)
  :
    Polynomial F
  :=
    built.free + ∑ port, Polynomial.C (weight port) * built.part points circuit port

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

/-- At a gate's point, each part takes the value that the wire coefficients put on that port. -/
theorem
  Algebraic.part_gate
    {points   : Fin gates → F}
    (distinct : Function.Injective points)
    (built    : Algebraic F wires)
    (circuit  : Circuit F gates wires)
    (port     : Port)
    (gate     : Fin gates)
  :
    (built.part points circuit port).eval (points gate) = circuit.loads built.wire port gate
  :=
    by
    rw [Algebraic.part, ← masked_mulVec, masked_gate distinct]
    rfl

/-- With every weight zero, an element is its free part. -/
theorem
  Algebraic.value_zero
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
  :
    built.value points circuit 0 = built.free
  :=
    by
    simp [Algebraic.value]

/-- With one weight set, an element is its free part plus that port's part. -/
theorem
  Algebraic.value_single
    (built   : Algebraic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (port    : Port)
    (scale   : F)
  :
    built.value points circuit (Pi.single port scale) = built.free + Polynomial.C scale * built.part points circuit port
  :=
    by
    rw [Algebraic.value, Finset.sum_eq_single port (fun other _ apart => by simp [apart]) (by simp)]
    simp
