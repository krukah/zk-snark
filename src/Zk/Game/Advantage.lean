import Zk.Game

variable
  {F      : Type}
  {G      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup Target]
  [Module F G]
  [Module F Target]

/-- Every successful breach becomes a strong Diffie–Hellman answer. -/
theorem
  solves_of_breaks
    {setup    : Setup F G Target}
    {hidden   : F}
    {breaker  : Setup F G Target → Breach F G}
    (trusted  : setup.Trusted hidden)
    (separate : setup.Nondegenerate)
    (nonzero  : setup.sealed 0 ≠ 0)
    (breaks   : (breaker setup).Breaks setup)
  :
    Solves setup hidden (solver breaker setup)
  :=
    have apart := apart_of_breaks trusted separate nonzero breaks
    ⟨apart, (reduce trusted separate nonzero apart breaks.1 breaks.2.1 breaks.2.2)⟩

open scoped Classical in
/-- Over a uniform hidden point, the solver wins at least as often as any breaker. -/
theorem
  advantage
    [Fintype F]
    {base     : G}
    {pairing  : G →ₗ[F] G →ₗ[F] Target}
    (separate : ∀ hidden, (Setup.ofHidden base pairing hidden).Nondegenerate)
    (nonzero  : base ≠ 0)
    (breaker  : Setup F G Target → Breach F G)
  :
    (Finset.univ.filter fun hidden =>
        (breaker (Setup.ofHidden base pairing hidden)).Breaks (Setup.ofHidden base pairing hidden)).card
      ≤ (Finset.univ.filter fun hidden =>
          Solves (Setup.ofHidden base pairing hidden) hidden (solver breaker (Setup.ofHidden base pairing hidden))).card
  :=
    Finset.card_le_card fun hidden member =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        solves_of_breaks (Setup.ofHidden_trusted base pairing hidden) (separate hidden) (by simpa [Setup.ofHidden])
          (Finset.mem_filter.mp member).2⟩
