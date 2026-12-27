import Zk.Reduce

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
    (setup  : Setup F G H Target)
    (breach : Breach F G)
  :
    Prop
  :=
    breach.lower ≠ breach.upper ∧
    setup.Verify breach.point breach.commit breach.lower breach.first ∧
    setup.Verify breach.point breach.commit breach.upper breach.second

/-- The strong Diffie–Hellman goal: a point, and the sealed inverse of its distance from `hidden`. -/
def
  Solves
    (setup  : Setup F G H Target)
    (hidden : F)
    (answer : F × G)
  :
    Prop
  :=
    hidden ≠ answer.1 ∧ answer.2 = (hidden - answer.1)⁻¹ • setup.sealed 0

/-- Turn a breach into an answer, using only public data. -/
def
  solver
    (breaker : Setup F G H Target → Breach F G)
    (setup   : Setup F G H Target)
  :
    F × G
  :=
    let breach := breaker setup
    (breach.point, (breach.upper - breach.lower)⁻¹ • (breach.first - breach.second))

/-- An opening at the hidden point itself pins the value down. -/
theorem
  opened_value
    {setup    : Setup F G H Target}
    {hidden   : F}
    {commit   : G}
    {value    : F}
    {reveal   : G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.paired ≠ 0)
    (opened   : setup.Verify hidden commit value reveal)
  :
    commit = value • setup.sealed 0
  :=
    by
    rw [
      Setup.Verify,
      trusted.lifted,
      sub_self,
      map_zero
    ] at opened
    exact sub_eq_zero.mp ((separate _ _ opened).resolve_right nonzero)

/-- A breach never happens at the hidden point. -/
theorem
  apart_of_breaks
    {setup    : Setup F G H Target}
    {hidden   : F}
    {breach   : Breach F G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.paired ≠ 0)
    (based    : setup.sealed 0 ≠ 0)
    (breaks   : breach.Breaks setup)
  :
    hidden ≠ breach.point
  :=
    by
    rintro rfl
    have lower := opened_value trusted separate nonzero breaks.2.1
    have upper := opened_value trusted separate nonzero breaks.2.2
    have scaled : (breach.lower - breach.upper) • setup.sealed 0 = 0 := by rw [sub_smul, ← lower, ← upper, sub_self]
    exact breaks.1 (sub_eq_zero.mp ((smul_eq_zero.mp scaled).resolve_right based))
