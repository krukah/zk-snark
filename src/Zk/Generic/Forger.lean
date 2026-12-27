import Zk.Encode.Degree
import Zk.Generic.Sound
import Zk.Grind

variable
  {F       : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  {N       : ℕ}
  {cap     : ℕ}
  [Field F]
  {points  : Fin gates → F}
  {circuit : Circuit F gates wires}

/-- An accepted algebraic proof whose extracted witness fails the circuit. -/
def
  Generic.Forges
    (proof   : Generic F wires)
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (point   : F)
  :
    Prop
  :=
    proof.Accepted points circuit point ∧ ¬ circuit.Satisfied (proof.witness circuit)

/-- An algebraic Peggy with `N` hash queries, each proof chosen from the other answers and committed under `cap`. -/
structure
  Forger
    (F       : Type)
    [Field F]
    (points  : Fin gates → F)
    (circuit : Circuit F gates wires)
    (N       : ℕ)
    (cap     : ℕ)
  where
    proof   : (index : Fin N) → ({other // other ≠ index} → F) → Generic F wires
    hidden  : ∀ index rest, (proof index rest).bundled.Private circuit
    capped  : ∀ index rest label, ((proof index rest).locked label).natDegree ≤ cap

/-- Some query's proof forges at that query's answer. -/
def
  Forger.Forged
    (forger : Forger F points circuit N cap)
    (table  : Fin N → F)
  :
    Prop
  :=
    ∃ index, (forger.proof index fun other => table other).Forges points circuit (table index)

open Classical in
/-- Each query's flaw, or a nonzero constant once the flaw vanishes. -/
noncomputable def
  Forger.grind
    (forger : Forger F points circuit N cap)
  :
    Grind F N (2 * cap + gates)
  where
    attempt := fun index rest =>
      if (forger.proof index rest).flaw points = 0 then 1 else (forger.proof index rest).flaw points
    nonzero := fun index rest => by
      split_ifs with flawless
      · exact one_ne_zero
      · exact flawless
    bounded := fun index rest => by
      split_ifs
      · simp
      · exact defect_degree (forger.capped index rest) (vanishing_degree points).le

/-- A forged table is a lucky one: the forging query's answer is a root of its flaw. -/
theorem
  Forger.lucky
    {forger   : Forger F points circuit N cap}
    {table    : Fin N → F}
    (distinct : Function.Injective points)
    (wide     : ∃ scale : F, scale ≠ 0 ∧ scale ≠ 1)
    (forged   : forger.Forged table)
  :
    forger.grind.Lucky table
  :=
    by
    obtain ⟨index, accepted, failed⟩ := forged
    have root := (Generic.sound distinct wide (forger.hidden index _) accepted).resolve_left failed
    refine ⟨index, ?_⟩
    simp only [Forger.grind, Polynomial.ne_zero_of_mem_roots root, ↓reduceIte]
    exact Polynomial.isRoot_of_mem_roots root

/-- Soundness under Fiat–Shamir: Peggy forges with chance at most `N (2 cap + gates) / |F|` over the hash. -/
theorem
  Forger.rare
    [Fintype F]
    (distinct : Function.Injective points)
    (wide     : ∃ scale : F, scale ≠ 0 ∧ scale ≠ 1)
    (forger   : Forger F points circuit N cap)
  :
    chance forger.Forged ≤ (N * (2 * cap + gates) : ℕ) / Fintype.card F
  :=
    (chance_le_of_imp fun _ => Forger.lucky distinct wide).trans forger.grind.rare
