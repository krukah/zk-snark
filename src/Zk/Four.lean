import Mathlib.Control.Basic
import Zk.Label

/-- One item for each label. -/
abbrev
  Four
    (Item : Type)
  :
    Type
  :=
    Label → Item

/-- Do the same step to the item at each label. -/
def
  Four.map
    {Item  : Type}
    {Other : Type}
    (items : Four Item)
    (step  : Item → Other)
  :
    Four Other
  :=
    fun label => step (items label)

/-- Give each label's step the item at the same label. -/
def
  Four.apply
    {Item  : Type}
    {Other : Type}
    (steps : Four (Item → Other))
    (items : Four Item)
  :
    Four Other
  :=
    fun label => steps label (items label)

/-- `<$>` is `Four.map`, `<*>` is `Four.apply`, and `pure` repeats one item. -/
instance
  :
    Applicative Four
  where
    pure item      := fun _ => item
    map step items := items.map step
    seq steps rest := steps.apply (rest ())

/-- The applicative laws hold label by label. -/
instance
  :
    LawfulApplicative Four
  where
    map_const      := rfl
    id_map _       := rfl
    seqLeft_eq _ _ := rfl
    seqRight_eq _ _ := rfl
    pure_seq _ _   := rfl
    map_pure _ _   := rfl
    seq_pure _ _   := rfl
    seq_assoc _ _ _ := rfl

/-- The claim holds at each label. -/
def
  Four.All
    (claims : Four Prop)
  :
    Prop
  :=
    ∀ label, claims label
