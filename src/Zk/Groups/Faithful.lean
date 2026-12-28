import Zk.Groups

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
  {groups : Groups F G H Target}
  {hidden : F}

/-- Pairing with the second generator loses nothing, and the first generator is nonzero. -/
structure
  Groups.Faithful
    (groups : Groups F G H Target)
  :
    Prop
  where
    separate : ∀ element, groups.pairing element groups.paired = 0 → element = 0
    based    : groups.base ≠ 0

/-- Against faithful groups, Victor's check says exactly what it should: the commit is the value plus
`hidden - point` times the reveal, each sealed. -/
theorem
  Groups.Faithful.verify_iff
    {point    : F}
    {commit   : G}
    {value    : F}
    {reveal   : G}
    (faithful : groups.Faithful)
  :
    (groups.setup hidden).Verify point commit value reveal ↔
      commit = value • groups.base + (hidden - point) • reveal
  :=
    by
    rw [(groups.trusted hidden).verify_iff, ← sub_eq_zero (a := commit)]
    simp only [Groups.setup, pow_zero, one_smul]
    exact ⟨faithful.separate _, fun same => by rw [same, map_zero, LinearMap.zero_apply]⟩
