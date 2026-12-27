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

open scoped Classical in
/-- Over a uniform hidden point, the solver wins at least as often as any breaker. -/
theorem
  advantage
    [Fintype F]
    {base     : G}
    {paired   : H}
    {pairing  : G →ₗ[F] H →ₗ[F] Target}
    (separate : ∀ hidden, (Setup.ofHidden base paired pairing hidden).Nondegenerate)
    (nonzero  : paired ≠ 0)
    (based    : base ≠ 0)
    (breaker  : Setup F G H Target → Breach F G)
  :
    let setup := Setup.ofHidden base paired pairing
    (Finset.univ.filter fun hidden => (breaker (setup hidden)).Breaks (setup hidden)).card
      ≤ (Finset.univ.filter fun hidden => Solves (setup hidden) hidden (solver breaker (setup hidden))).card
  :=
    Finset.card_le_card fun hidden member =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        solves_of_breaks (Setup.ofHidden_trusted base paired pairing hidden) (separate hidden) nonzero
          (by simpa [Setup.ofHidden]) (Finset.mem_filter.mp member).2⟩

/-- The pairing sees everything, and both generators are nonzero. -/
structure
  Faithful
    (base    : G)
    (paired  : H)
    (pairing : G →ₗ[F] H →ₗ[F] Target)
  :
    Prop
  where
    separate : ∀ hidden, (Setup.ofHidden base paired pairing hidden).Nondegenerate
    nonzero  : paired ≠ 0
    based    : base ≠ 0

/-- Binding: over a uniform hidden point, a breaker wins no more often than a strong Diffie–Hellman solver. -/
theorem
  binding
    [Fintype F]
    {base     : G}
    {paired   : H}
    {pairing  : G →ₗ[F] H →ₗ[F] Target}
    (faithful : Faithful base paired pairing)
    (breaker  : Setup F G H Target → Breach F G)
  :
    let setup := Setup.ofHidden base paired pairing
    chance (fun hidden => (breaker (setup hidden)).Breaks (setup hidden)) ≤
      chance (fun hidden => Solves (setup hidden) hidden (solver breaker (setup hidden)))
  :=
    chance_mono (advantage faithful.separate faithful.nonzero faithful.based breaker)
