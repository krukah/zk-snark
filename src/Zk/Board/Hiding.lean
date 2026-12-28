import Zk.Chance.Near
import Zk.Simulate.Exact

variable
  {F        : Type}
  {G        : Type}
  {H        : Type}
  {Target   : Type}
  {gates    : ℕ}
  {wires    : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]
  {board    : Board F G H Target gates wires}
  {trapdoor : Trapdoor F}
  {circuit  : Circuit F gates wires}

/-- One uniform draw: the hash table and Peggy's linear masks. -/
abbrev
  Draw
    (F : Type)
    (G : Type)
  :
    Type
  :=
    (Four G → F) × Three (F × F)

/-- Peggy's proof for one draw, with Fiat–Shamir as a random oracle: the table's answer to the commits. -/
noncomputable def
  Board.drawn
    (board   : Board F G H Target gates wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (draw    : Draw F G)
  :
    Proof F G G G
  :=
    board.toolkit.prove (fun _ => draw.1) circuit secret fun port => linear (draw.2 port)

/-- The simulator's proof for one draw of a hash table and of values to open. -/
noncomputable def
  Board.faked
    (board    : Board F G H Target gates wires)
    (trapdoor : Trapdoor F)
    (circuit  : Circuit F gates wires)
    (draw     : (Four G → F) × (Three F × Three F))
  :
    Proof F G G G
  :=
    board.simulate trapdoor (fun _ => draw.1) circuit draw.2

variable
  [Fintype F]
  [Fintype G]
  [DecidableEq G]

/-- Simulation: for a satisfying secret, any event's chance is within `(gates + 1) / |F|` of its chance under the
simulator, which never sees the secret. -/
theorem
  Board.simulates
    {secret  : Fin wires → F}
    (honest  : board.Honest trapdoor)
    (correct : circuit.Satisfied secret)
    (event   : Proof F G G G → Prop)
  :
    |chance (fun draw => event (board.drawn circuit secret draw)) -
      chance (fun draw => event (board.faked trapdoor circuit draw))| ≤ (gates + 1 : ℕ) / Fintype.card F
  :=
    let move := Equiv.prodShear (Equiv.refl _) fun table => honest.view (fun _ => table) circuit secret
    (chance_near move _ _ (fun draw clear => honest.simulated correct (fun _ => draw.1) draw.2 clear) event).trans
      (chance_unclear_le trapdoor.hidden board.points (board.commits circuit secret))

/-- Zero-knowledge: between any two satisfying secrets, any event's chance moves by at most `2 (gates + 1) / |F|`. -/
theorem
  Board.hiding
    {first     : Fin wires → F}
    {second    : Fin wires → F}
    (honest    : board.Honest trapdoor)
    (satisfies : circuit.Satisfied first)
    (satisfied : circuit.Satisfied second)
    (event     : Proof F G G G → Prop)
  :
    |chance (fun draw => event (board.drawn circuit first draw)) -
      chance (fun draw => event (board.drawn circuit second draw))| ≤ (2 * (gates + 1) : ℕ) / Fintype.card F
  :=
    by
    have near := Board.simulates honest satisfies event
    have back := Board.simulates honest satisfied event
    rw [abs_sub_comm] at back
    refine (abs_sub_le _ _ _).trans ((add_le_add near back).trans_eq ?_)
    push_cast
    ring
