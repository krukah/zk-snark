import Zk.Simulate.Count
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
  {circuit : Circuit F gates wires}
  {blocks  : Circuit F gates wires → Blocks G H wires}
  {weight  : Four F}

/-- Fiat–Shamir as a random oracle: the sampled point is one table's answer to the commits. -/
def
  oracle
    (table : Four G → F)
  :
    Circuit F gates wires → Four G → F
  :=
    fun _ commits => table commits

/-- The real proof for one hash table, one secret and one choice of masks. -/
noncomputable def
  realProof
    (setup   : Setup F G H Target)
    (points  : Fin gates → F)
    (blocks  : Circuit F gates wires → Blocks G H wires)
    (circuit : Circuit F gates wires)
    (secret  : Fin wires → F)
    (table   : Four G → F)
    (masks   : Four (F × F))
  :
    Proof F G G G
  :=
    prove (snark setup points (oracle table) (bundleFrom blocks)) circuit secret fun label => linear (masks label)

open scoped Classical in
/-- For one table, the real proofs and the simulated ones differ only where the table hits a blocked point. -/
theorem
  table_close
    [Fintype F]
    {secret    : Fin wires → F}
    (outside   : (vanishing points).eval hidden ≠ 0)
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
    (distinct  : Function.Injective points)
    (correct   : circuit.Satisfied secret)
    (event     : Proof F G G G → Prop)
    (table     : Four G → F)
  :
    let share := (blocks circuit).opened circuit
    let commitsOf := fun masks : Four (F × F) =>
      (encode points circuit secret fun label => linear (masks label)).map setup.commit
    let real := (Finset.univ.filter fun masks => event (realProof setup points blocks circuit secret table masks)).card
    let fake := (Finset.univ.filter fun view =>
      event (simulate (setup.sealed 0) hidden weight points (oracle table) circuit share view)).card
    let bad := (Finset.univ.filter fun masks => ¬ Clear hidden points (table (commitsOf masks))).card
    real ≤ fake + bad ∧ fake ≤ real + bad
  :=
    shifted_card (view (base := setup.sealed 0) (oracle table) circuit secret outside) _ _ _
      (fun masks clear => simulated trusted published distinct correct masks clear) event
