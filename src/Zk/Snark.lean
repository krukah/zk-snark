import Zk.Complete
import Zk.Encode.Identity
import Zk.Kzg

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  {Bundle : Type}
  {gates  : ℕ}
  {wires  : ℕ}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- The concrete tools: Lagrange encoding with masks, and KZG commits and reveals. -/
noncomputable def
  snark
    (setup  : Setup F G H Target)
    (points : Fin gates → F)
    (sample : Circuit F gates wires → Four G → F)
    (bundle : Circuit F gates wires → (Fin wires → F) → Four (Polynomial F) → Bundle)
  :
    Toolkit F G G Bundle (Four (Polynomial F)) gates wires
  :=
    {
      encode := encode points
      commit := setup.commit
      sample := sample
      reveal := setup.reveal
      bundle := bundle
    }

/-- An honest Peggy using the concrete tools always convinces Victor. -/
theorem
  snark_complete
    {setup    : Setup F G H Target}
    {hidden   : F}
    {points   : Fin gates → F}
    {sample   : Circuit F gates wires → Four G → F}
    {bundle   : Circuit F gates wires → (Fin wires → F) → Four (Polynomial F) → Bundle}
    {tether   : Circuit F gates wires → Four G → Bundle → Prop}
    {circuit  : Circuit F gates wires}
    {secret   : Fin wires → F}
    {masks    : Four (Polynomial F)}
    (trusted  : setup.Trusted hidden)
    (distinct : Function.Injective points)
    (bundles  : Bundles (snark setup points sample bundle) tether)
    (correct  : circuit.Satisfied secret)
  :
    let toolkit := snark setup points sample bundle
    Accepts sample setup.Verify tether (vanishing points) circuit (prove toolkit circuit secret masks)
  :=
    complete (encode_encodes distinct) (kzg_reveals trusted) bundles correct
