import Zk.Groups
import Zk.Reduce

variable
  {F      : Type}
  {G      : Type}
  {H      : Type}
  {Target : Type}
  [Field F]
  [AddCommGroup G]
  [AddCommGroup H]
  [AddCommGroup Target]
  [Module F G]
  [Module F H]
  [Module F Target]

/-- The pairing sees everything, and both generators are nonzero. -/
structure
  Groups.Faithful
    (groups : Groups F G H Target)
  :
    Prop
  where
    separate : ∀ hidden, (groups.setup hidden).Nondegenerate
    nonzero  : groups.paired ≠ 0
    based    : groups.base ≠ 0
