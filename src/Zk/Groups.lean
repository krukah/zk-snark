import Zk.Setup.Trusted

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

/-- The public generators and pairing, before any hidden point is chosen. -/
structure
  Groups
    (F      : Type)
    (G      : Type)
    (H      : Type)
    (Target : Type)
    [Field F]
    [AddCommGroup G]
    [AddCommGroup H]
    [AddCommGroup Target]
    [Module F G]
    [Module F H]
    [Module F Target]
  where
    base    : G
    paired  : H
    pairing : G →ₗ[F] H →ₗ[F] Target

/-- The setup made from one hidden point. -/
def
  Groups.setup
    (groups : Groups F G H Target)
    (hidden : F)
  :
    Setup F G H Target
  :=
    { sealed := fun power => hidden ^ power • groups.base, paired := groups.paired,
      lifted := hidden • groups.paired, pairing := groups.pairing }

/-- The setup made from one hidden point is trusted. -/
theorem
  Groups.trusted
    (groups : Groups F G H Target)
    (hidden : F)
  :
    (groups.setup hidden).Trusted hidden
  :=
    { powers := fun power => by simp [Groups.setup], lifted := rfl }
