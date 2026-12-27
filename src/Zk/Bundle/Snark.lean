import Zk.Bundle.Complete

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

/-- Honest bundles pass Victor's check. -/
theorem
  bundles
    {setup     : Setup F G H Target}
    {hidden    : F}
    {points    : Fin gates → F}
    {sample    : Circuit F gates wires → Four G → F}
    {blocks    : Circuit F gates wires → Blocks G H wires}
    {weight    : Four F}
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
  :
    Bundles (snark setup points sample (bundleFrom blocks)) (Tethered setup blocks)
  :=
    by
    intro circuit secret masks satisfied
    simp only [
      Tethered,
      bundle_opened satisfied.2,
      snark,
      Four.map,
      commit_eq trusted,
      bundle_value (published circuit),
      (published circuit).weighted,
      map_smul,
      LinearMap.smul_apply,
      smul_smul
    ]
    module

/-- The whole concrete SNARK, bundles included, always accepts an honest Peggy. -/
theorem
  snark_complete'
    {setup     : Setup F G H Target}
    {hidden    : F}
    {points    : Fin gates → F}
    {sample    : Circuit F gates wires → Four G → F}
    {blocks    : Circuit F gates wires → Blocks G H wires}
    {weight    : Four F}
    {circuit   : Circuit F gates wires}
    {secret    : Fin wires → F}
    {masks     : Four (Polynomial F)}
    (trusted   : setup.Trusted hidden)
    (published : ∀ circuit, (blocks circuit).Trusted (setup.sealed 0) setup.paired hidden weight points circuit)
    (distinct  : Function.Injective points)
    (correct   : circuit.Satisfied secret)
  :
    let toolkit := snark setup points sample (bundleFrom blocks)
    Accepts sample setup.Verify (Tethered setup blocks) (vanishing points) circuit (prove toolkit circuit secret masks)
  :=
    snark_complete trusted distinct (bundles trusted published) correct
