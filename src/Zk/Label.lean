import Zk.Port

/-- The names of the four polynomials: one for each port, and the quotient `h`. -/
inductive
  Label
  where
  | of (port : Port)
  | h
  deriving DecidableEq

/-- The four labels, listed. -/
instance
  Label.instFintype
  :
    Fintype Label
  where
    elems    := {.of .a, .of .b, .of .c, .h}
    complete := fun label => by rcases label with (_ | _ | _) | _ <;> decide

/-- One item for each label. -/
abbrev
  Four
    (Item : Type)
  :
    Type
  :=
    Label → Item
