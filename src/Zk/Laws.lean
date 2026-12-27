import Zk.Toolkit

/-- Whatever the randomness, a satisfying secret encodes to polynomials that satisfy the identity. -/
def
  Encodes
    {F      : Type}
    {Random : Type}
    {gates  : ℕ}
    {wires  : ℕ}
    [Field F]
    (encode : Circuit F gates wires → (Fin wires → F) → Random → Four (Polynomial F))
    (vanish : Polynomial F)
  :
    Prop
  :=
    ∀ circuit secret random, circuit.Satisfied secret →
      let encoded := encode circuit secret random
      encoded .a * encoded .b - encoded .c = encoded .h * vanish

/-- An honest reveal of a true value passes. -/
def
  Reveals
    {F      : Type}
    {Commit : Type}
    {Reveal : Type}
    [Field F]
    (commit : Polynomial F → Commit)
    (reveal : F → Polynomial F → Reveal)
    (verify : F → Commit → F → Reveal → Prop)
  :
    Prop
  :=
    ∀ point poly, verify point (commit poly) (poly.eval point) (reveal point poly)

/-- An honest bundle passes. -/
def
  Bundles
    {F       : Type}
    {Commit  : Type}
    {Reveal  : Type}
    {Bundle  : Type}
    {Random  : Type}
    {gates   : ℕ}
    {wires   : ℕ}
    [Field F]
    (toolkit : Toolkit F Commit Reveal Bundle Random gates wires)
    (tether  : Circuit F gates wires → Four Commit → Bundle → Prop)
  :
    Prop
  :=
    ∀ circuit secret random, circuit.Satisfied secret →
      let commits := (toolkit.encode circuit secret random).map toolkit.commit
      tether circuit commits (toolkit.bundle circuit secret random)

/-- Whatever `verify` accepts is a value of the polynomial locked inside the commit. -/
def
  Binding
    {F      : Type}
    {Commit : Type}
    {Reveal : Type}
    [Field F]
    (locked : Commit → Polynomial F)
    (verify : F → Commit → F → Reveal → Prop)
  :
    Prop
  :=
    ∀ point commit value reveal, verify point commit value reveal → value = (locked commit).eval point
