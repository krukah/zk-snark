import Mathlib.Algebra.Polynomial.Eval.Defs
import Zk.Circuit
import Zk.Four

/-- The tools Peggy uses, whatever is inside them. -/
structure
  Toolkit
    (F      : Type)
    (Commit : Type)
    (Reveal : Type)
    (Bundle : Type)
    (Random : Type)
    (gates  : ℕ)
    (wires  : ℕ)
    [Field F]
  where
    encode : Circuit F gates wires → (Fin wires → F) → Random → Four (Polynomial F)
    commit : Polynomial F → Commit
    sample : Circuit F gates wires → Four Commit → F
    reveal : F → Polynomial F → Reveal
    bundle : Circuit F gates wires → (Fin wires → F) → Random → Bundle
