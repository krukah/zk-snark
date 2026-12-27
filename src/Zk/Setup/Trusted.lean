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

/-- The sealed powers are the powers of `hidden`, and the lifted element is `hidden` times the paired one. -/
structure
  Setup.Trusted
    (setup  : Setup F G H Target)
    (hidden : F)
  :
    Prop
  where
    powers : ∀ power, setup.sealed power = hidden ^ power • setup.sealed 0
    lifted : setup.lifted = hidden • setup.paired
