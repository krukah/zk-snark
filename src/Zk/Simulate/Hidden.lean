import Zk.Simulate.Zero

variable
  {F       : Type}
  {G       : Type}
  {H       : Type}
  {Target  : Type}
  {gates   : ℕ}
  {wires   : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]
  {setup   : Setup F G H Target}
  {hidden  : F}
  {points  : Fin gates → F}
  {sample  : Circuit F gates wires → Four G → F}
  {circuit : Circuit F gates wires}

open scoped Classical in
/-- Under uniform masks, a proof lands in any set exactly as often as the simulator's output does. -/
theorem
  simulates
    {blocks    : Circuit F gates wires → Blocks G H wires}
    {weight    : Four F}
    {secret    : Fin wires → F}
    [Fintype F]
    (outside   : (vanishing points).eval hidden ≠ 0)
    (avoids    : Avoids hidden points sample circuit)
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
    (distinct  : Function.Injective points)
    (correct   : circuit.Satisfied secret)
    (event     : Proof F G G G → Prop)
  :
    let toolkit := snark setup points sample (bundleFrom blocks)
    let share := (blocks circuit).opened circuit
    (Finset.univ.filter fun masks : Four (F × F) =>
        event (prove toolkit circuit secret fun label => linear (masks label))).card
      = (Finset.univ.filter fun view =>
        event (simulate (setup.sealed 0) hidden weight points sample circuit share view)).card
  :=
    Finset.card_equiv (view (base := setup.sealed 0) secret outside avoids) fun masks => by
      simp only [
        Finset.mem_filter,
        Finset.mem_univ,
        true_and,
        simulated (outside := outside) (avoids := avoids) trusted published distinct correct masks
      ]

open scoped Classical in
/-- Zero-knowledge: under uniform masks, the proofs of any two secrets are distributed alike. -/
theorem
  zero_knowledge
    {blocks    : Circuit F gates wires → Blocks G H wires}
    {weight    : Four F}
    {first     : Fin wires → F}
    {second    : Fin wires → F}
    [Fintype F]
    (outside   : (vanishing points).eval hidden ≠ 0)
    (avoids    : Avoids hidden points sample circuit)
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
    (distinct  : Function.Injective points)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    let toolkit := snark setup points sample (bundleFrom blocks)
    (Finset.univ.filter fun masks : Four (F × F) =>
        event (prove toolkit circuit first fun label => linear (masks label))).card
      = (Finset.univ.filter fun masks : Four (F × F) =>
        event (prove toolkit circuit second fun label => linear (masks label))).card
  :=
    (simulates outside avoids trusted published distinct satisfies event).trans
      (simulates outside avoids trusted published distinct satisfied event).symm
