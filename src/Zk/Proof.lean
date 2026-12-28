import Zk.Label

/-- Everything Peggy sends to Victor. -/
structure
  Proof
    (F      : Type)
    (Commit : Type)
    (Reveal : Type)
    (Bundle : Type)
  where
    commits : Four Commit
    scalars : Four F
    reveals : Four Reveal
    bundled : Bundle
