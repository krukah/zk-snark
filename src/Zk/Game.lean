import Zk.Reduce

variable
  {F      : Type}
  {G      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup Target]
  [Module F G]
  [Module F Target]

/-- The setup made from one hidden point. -/
def
  Setup.ofHidden
    (base    : G)
    (pairing : G →ₗ[F] G →ₗ[F] Target)
    (hidden  : F)
  :
    Setup F G Target
  :=
    { sealed := fun power => hidden ^ power • base, pairing := pairing }

theorem
  Setup.ofHidden_trusted
    (base    : G)
    (pairing : G →ₗ[F] G →ₗ[F] Target)
    (hidden  : F)
  :
    (Setup.ofHidden base pairing hidden).Trusted hidden
  :=
    fun power => by simp [Setup.ofHidden]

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
    (setup  : Setup F G Target)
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
    (setup  : Setup F G Target)
    (hidden : F)
    (answer : F × G)
  :
    Prop
  :=
    hidden ≠ answer.1 ∧ answer.2 = (hidden - answer.1)⁻¹ • setup.sealed 0

/-- Turn a breach into an answer, using only public data. -/
def
  solver
    (breaker : Setup F G Target → Breach F G)
    (setup   : Setup F G Target)
  :
    F × G
  :=
    let breach := breaker setup
    (breach.point, (breach.upper - breach.lower)⁻¹ • (breach.first - breach.second))

/-- An opening at the hidden point itself pins the value down. -/
theorem
  opened_value
    {setup    : Setup F G Target}
    {hidden   : F}
    {commit   : G}
    {value    : F}
    {reveal   : G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.sealed 0 ≠ 0)
    (opened   : setup.Verify hidden commit value reveal)
  :
    commit = value • setup.sealed 0
  :=
    by
    rw [
      Setup.Verify,
      trusted 1,
      pow_one,
      sub_self,
      map_zero,
      LinearMap.zero_apply
    ] at opened
    exact sub_eq_zero.mp ((separate _ _ opened).resolve_right nonzero)

/-- A breach never happens at the hidden point. -/
theorem
  apart_of_breaks
    {setup    : Setup F G Target}
    {hidden   : F}
    {breach   : Breach F G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.sealed 0 ≠ 0)
    (breaks   : breach.Breaks setup)
  :
    hidden ≠ breach.point
  :=
    by
    rintro rfl
    have lower := opened_value trusted separate nonzero breaks.2.1
    have upper := opened_value trusted separate nonzero breaks.2.2
    have scaled : (breach.lower - breach.upper) • setup.sealed 0 = 0 := by rw [sub_smul, ← lower, ← upper, sub_self]
    exact breaks.1 (sub_eq_zero.mp ((smul_eq_zero.mp scaled).resolve_right nonzero))
