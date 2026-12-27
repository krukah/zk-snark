import Zk.Game
import Zk.Odds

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

/-- Every successful breach becomes a strong Diffie–Hellman answer. -/
theorem
  solves_of_breaks
    {setup    : Setup F G H Target}
    {hidden   : F}
    {breaker  : Setup F G H Target → Breach F G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.paired ≠ 0)
    (based    : setup.sealed 0 ≠ 0)
    (breaks   : (breaker setup).Breaks setup)
  :
    Solves setup hidden (solver breaker setup)
  :=
    have apart := apart_of_breaks trusted separate nonzero based breaks
    ⟨apart, (reduce trusted separate nonzero apart breaks.1 breaks.2.1 breaks.2.2)⟩

/-- The pairing sees everything, and both generators are nonzero. -/
structure
  Groups.Faithful
    (groups : Groups F G H Target)
  :
    Prop
  where
    separate : ∀ hidden, (groups.setup hidden).Nondegenerate
    nonzero  : groups.paired ≠ 0
    based    : groups.base ≠ 0

/-- The breaker opens one commit to two values under the setup of this hidden point. -/
def
  Groups.Broken
    (groups  : Groups F G H Target)
    (breaker : Setup F G H Target → Breach F G)
    (hidden  : F)
  :
    Prop
  :=
    (breaker (groups.setup hidden)).Breaks (groups.setup hidden)

/-- The solver built from the breaker answers strong Diffie–Hellman for this hidden point. -/
def
  Groups.Solved
    (groups  : Groups F G H Target)
    (breaker : Setup F G H Target → Breach F G)
    (hidden  : F)
  :
    Prop
  :=
    Solves (groups.setup hidden) hidden (solver breaker (groups.setup hidden))

variable
  {groups : Groups F G H Target}

open scoped Classical in
/-- Over every hidden point, the solver wins at least as often as the breaker. -/
theorem
  Groups.Faithful.advantage
    [Fintype F]
    (faithful : groups.Faithful)
    (breaker  : Setup F G H Target → Breach F G)
  :
    (Finset.univ.filter (groups.Broken breaker)).card ≤ (Finset.univ.filter (groups.Solved breaker)).card
  :=
    Finset.card_le_card fun hidden member =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        solves_of_breaks (groups.trusted hidden) (faithful.separate hidden) faithful.nonzero
          (by simpa [Groups.setup] using faithful.based) (Finset.mem_filter.mp member).2⟩

/-- Binding: over a uniform hidden point, a breaker wins no more often than a strong Diffie–Hellman solver. -/
theorem
  Groups.binding
    [Fintype F]
    (faithful : groups.Faithful)
    (breaker  : Setup F G H Target → Breach F G)
  :
    chance (groups.Broken breaker) ≤ chance (groups.Solved breaker)
  :=
    by
    classical
    exact chance_mono (faithful.advantage breaker)
