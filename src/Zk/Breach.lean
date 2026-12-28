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

/-- An attempt to open one commit at one point to two values. -/
structure
  Breach
    (F : Type)
    (G : Type)
  where
    point  : F
    commit : G
    lower  : F
    upper  : F
    first  : G
    second : G

/-- Both openings pass, for different values. -/
def
  Breach.Breaks
    (breach : Breach F G)
    (setup  : Setup F G H Target)
  :
    Prop
  :=
    breach.lower ≠ breach.upper ∧
    setup.Verify breach.point breach.commit breach.lower breach.first ∧
    setup.Verify breach.point breach.commit breach.upper breach.second

/-- The strong Diffie–Hellman answer a breach gives away, from public data alone. -/
def
  Breach.answer
    (breach : Breach F G)
  :
    F × G
  :=
    (breach.point, (breach.upper - breach.lower)⁻¹ • (breach.first - breach.second))
