import Zk.Board
import Zk.Chance
import Zk.Game.Advantage
import Zk.Generic.Sound
import Zk.Odds
import Zk.Simulate.Statistical

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- The secret the extractor reads off an algebraic proof: the bundle's wire coefficients, plus the public values. -/
def
  Generic.witness
    (proof   : Generic F wires)
    (circuit : Circuit F gates wires)
  :
    Fin wires → F
  :=
    proof.bundled.wire + circuit.publics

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

/-- Completeness: an honest Peggy always convinces Victor. -/
theorem
  Board.complete
    {board    : Board F G H Target gates wires}
    {trapdoor : Trapdoor F}
    {sample   : Circuit F gates wires → Four G → F}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    (honest   : board.Honest trapdoor)
    (correct  : circuit.Satisfied secret)
    (masks    : Four (Polynomial F))
  :
    board.Accepts sample circuit (board.prove sample circuit secret masks)
  :=
    snark_complete' honest.trusted honest.published honest.distinct correct

/-- Knowledge soundness: an accepted algebraic proof yields a satisfying secret, or the sampled point was a root. -/
theorem
  Generic.sound
    {proof    : Generic F wires}
    {points   : Fin gates → F}
    {circuit  : Circuit F gates wires}
    {point    : F}
    (distinct : Function.Injective points)
    (wide     : ∃ scale : F, scale ≠ 0 ∧ scale ≠ 1)
    (hidden   : proof.bundled.Private circuit)
    (accepted : proof.Accepted points circuit point)
  :
    circuit.Satisfied (proof.witness circuit) ∨ point ∈ (defect (vanishing points) proof.locked).roots
  :=
    have ⟨_, nonzero, nonunit⟩ := wide
    generic_sound distinct accepted nonzero nonunit hidden

/-- A lucky point is rare: `N` attempts of degree `d` find a root with chance at most `N d / |F|`. -/
theorem
  lucky
    [Fintype F]
    {N       : ℕ}
    {d       : ℕ}
    (attempt : (index : Fin N) → ({other // other ≠ index} → F) → Polynomial F)
    (nonzero : ∀ index rest, attempt index rest ≠ 0)
    (bounded : ∀ index rest, (attempt index rest).natDegree ≤ d)
  :
    chance (fun table : Fin N → F => ∃ index, (attempt index fun other => table other).IsRoot (table index)) ≤
      (N * d : ℕ) / Fintype.card F
  :=
    by
    classical
    refine chance_le_share Fintype.card_pos ?_
    convert grinding attempt nonzero bounded

/-- Zero-knowledge: any event's chance moves by at most `2 (gates + 1) / |F|` between two secrets. -/
theorem
  Board.hiding
    [Fintype F]
    [Fintype G]
    [DecidableEq G]
    {board     : Board F G H Target gates wires}
    {trapdoor  : Trapdoor F}
    {circuit   : Circuit F gates wires}
    {first     : Fin wires → F}
    {second    : Fin wires → F}
    (honest    : board.Honest trapdoor)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    chance (fun draw => event (board.drawn circuit first draw)) ≤
      chance (fun draw => event (board.drawn circuit second draw)) + (2 * (gates + 1) : ℕ) / Fintype.card F
  :=
    by
    refine chance_le_add Fintype.card_pos ?_
    convert zero_knowledge honest.outside honest.trusted honest.published honest.distinct satisfies satisfied event
      using 4
    all_goals first | exact Iff.rfl | rfl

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
