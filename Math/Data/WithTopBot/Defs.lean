module

public import Math.Order.TopBot.Defs
public import Math.Order.Defs

namespace Math

public inductive WithTop (α: Type u) where
| top
| of (val: α)

public inductive WithBot (α: Type u) where
| of (val: α)
| bot

public instance : Top (WithTop α) where
  top := .top
public instance : Bot (WithBot α) where
  bot := .bot
public instance : Coe α (WithBot α) where
  coe := .of
public instance : Coe α (WithTop α) where
  coe := .of

attribute [coe] WithTop.of WithBot.of

public protected inductive WithTop.LE [LE α] : WithTop α -> WithTop α -> Prop where
| top : WithTop.LE a ⊤
| of {a b: α} : a ≤ b -> WithTop.LE a b

public protected inductive WithBot.LE [LE α] : WithBot α -> WithBot α -> Prop where
| bot : WithBot.LE ⊥ a
| of {a b: α} : a ≤ b -> WithBot.LE a b

public protected inductive WithTop.LT [LT α] : WithTop α -> WithTop α -> Prop where
| top {a: α} : WithTop.LT a ⊤
| of {a b: α} : a < b -> WithTop.LT a b

public protected inductive WithBot.LT [LT α] : WithBot α -> WithBot α -> Prop where
| bot {a: α} : WithBot.LT ⊥ a
| of {a b: α} : a < b -> WithBot.LT a b

@[expose] public def WithTop.ble [LE α] [DecidableLE α] : WithTop α -> WithTop α -> Bool
| _, .top => true
| (a: α), (b: α) => a ≤ b
| .top, _ => false

@[expose] public def WithTop.blt [LT α] [DecidableLT α] : WithTop α -> WithTop α -> Bool
| (_: α), .top => true
| (a: α), (b: α) => a < b
| .top, _ => false

@[expose] public def WithBot.ble [LE α] [DecidableLE α] : WithBot α -> WithBot α -> Bool
| .bot, _ => true
| (a: α), (b: α) => a ≤ b
| _, .bot => false

@[expose] public def WithBot.blt [LT α] [DecidableLT α] : WithBot α -> WithBot α -> Bool
| .bot, (_: α) => true
| (a: α), (b: α) => a < b
| _, .bot => false

public instance [LE α] : LE (WithTop α) where
  le := WithTop.LE
public instance [LT α] : LT (WithTop α) where
  lt := WithTop.LT
public instance [LE α] : LE (WithBot α) where
  le := WithBot.LE
public instance [LT α] : LT (WithBot α) where
  lt := WithBot.LT

public instance [LE α] [DecidableLE α] (a b: WithTop α) : Decidable (a ≤ b) :=
  decidable_of_bool (WithTop.ble a b) <| by
    cases a <;> cases b <;> dsimp [WithTop.ble]
    all_goals apply Iff.intro
    any_goals (intro; contradiction)
    any_goals (intro; rfl)
    any_goals (intro; apply WithTop.LE.top)
    intro h; apply WithTop.LE.of (of_decide_eq_true h)
    intro h; cases h with | of h =>
    apply decide_eq_true h

public instance [LT α] [DecidableLT α] (a b: WithTop α) : Decidable (a < b) :=
  decidable_of_bool (WithTop.blt a b) <| by
    cases a <;> cases b <;> dsimp [WithTop.blt]
    all_goals apply Iff.intro
    any_goals (intro; contradiction)
    any_goals (intro; rfl)
    any_goals (intro; apply WithTop.LT.top)
    intro h; apply WithTop.LT.of (of_decide_eq_true h)
    intro h; cases h with | of h =>
    apply decide_eq_true h

public instance [LE α] [DecidableLE α] (a b: WithBot α) : Decidable (a ≤ b) :=
  decidable_of_bool (WithBot.ble a b) <| by
    cases a <;> cases b <;> dsimp [WithBot.ble]
    all_goals apply Iff.intro
    any_goals (intro; contradiction)
    any_goals (intro; rfl)
    any_goals (intro; apply WithBot.LE.bot)
    intro h; apply WithBot.LE.of (of_decide_eq_true h)
    intro h; cases h with | of h =>
    apply decide_eq_true h

public instance [LT α] [DecidableLT α] (a b: WithBot α) : Decidable (a < b) :=
  decidable_of_bool (WithBot.blt a b) <| by
    cases a <;> cases b <;> dsimp [WithBot.blt]
    all_goals apply Iff.intro
    any_goals (intro; contradiction)
    any_goals (intro; rfl)
    any_goals (intro; apply WithBot.LT.bot)
    intro h; apply WithBot.LT.of (of_decide_eq_true h)
    intro h; cases h with | of h =>
    apply decide_eq_true h

@[elab_as_elim, cases_eliminator]
public def WithTop.cases {motive: WithTop α -> Sort*} (top: motive ⊤) (of: ∀a: α, motive a) : ∀a, motive a
| .of _ => of _
| .top => top

@[elab_as_elim, cases_eliminator]
public def WithBot.cases {motive: WithBot α -> Sort*} (bot: motive ⊥) (of: ∀a: α, motive a) : ∀a, motive a
| .of _ => of _
| .bot => bot

public instance [LE α] [LT α] [IsLawfulLT α] : IsLawfulLT (WithTop α) where
  lt_iff_le_and_not_ge {a b} := by
    apply Iff.intro
    · intro h; cases h <;> apply And.intro
      · apply WithTop.LE.top
      · nofun
      · apply WithTop.LE.of
        apply le_of_lt; assumption
      · intro h; cases h with | of h =>
        apply not_lt_of_le h; assumption
    · intro ⟨h, g⟩; cases h; cases a
      exfalso; apply g; apply WithTop.LE.top
      apply WithTop.LT.top
      apply WithTop.LT.of
      apply lt_iff_le_and_not_ge.mpr
      apply And.intro; assumption; intro h; apply g
      apply WithTop.LE.of; assumption

public instance [LE α] [LT α] [IsLawfulLT α] : IsLawfulLT (WithBot α) where
  lt_iff_le_and_not_ge {a b} := by
    apply Iff.intro
    · intro h; cases h <;> apply And.intro
      · apply WithBot.LE.bot
      · nofun
      · apply WithBot.LE.of
        apply le_of_lt; assumption
      · intro h; cases h with | of h =>
        apply not_lt_of_le h; assumption
    · intro ⟨h, g⟩; cases h; cases b
      exfalso; apply g; apply WithBot.LE.bot
      apply WithBot.LT.bot
      apply WithBot.LT.of
      apply lt_iff_le_and_not_ge.mpr
      apply And.intro; assumption; intro h; apply g
      apply WithBot.LE.of; assumption

public instance [LE α] [LT α] [IsPreorder α] : IsPreorder (WithTop α) where
  refl
  | .top => WithTop.LE.top
  | .of a => WithTop.LE.of (le_refl _)
  htrans {a b c} h g := by
    cases h <;> cases g
    any_goals apply WithTop.LE.top
    apply WithTop.LE.of
    apply le_trans <;> assumption

public instance [LE α] [LT α] [IsPreorder α] : IsPreorder (WithBot α) where
  refl
  | .bot => WithBot.LE.bot
  | .of a => WithBot.LE.of (le_refl _)
  htrans {a b c} h g := by
    cases h <;> cases g
    any_goals apply WithBot.LE.bot
    apply WithBot.LE.of
    apply le_trans <;> assumption

public instance [LE α] [LT α] [IsPartialOrder α] : IsPartialOrder (WithTop α) where
  antisymm {a b} h g := by
    cases h <;> cases g; rfl
    congr; apply le_antisymm <;> assumption

public instance [LE α] [LT α] [IsPartialOrder α] : IsPartialOrder (WithBot α) where
  antisymm {a b} h g := by
    cases h <;> cases g; rfl
    congr; apply le_antisymm <;> assumption

public instance [LE α] [LT α] [IsLinearOrder α] : IsLinearOrder (WithTop α) where
  connected a b := by
    cases a <;> cases b
    right; left; rfl
    right; right; apply WithTop.LT.top
    left; apply WithTop.LT.top
    rename_i a b
    rcases lt_connected a b with h | h | h
    left; apply WithTop.LT.of; assumption
    right; left; congr
    right; right; apply WithTop.LT.of; assumption

public instance [LE α] [LT α] [IsLinearOrder α] : IsLinearOrder (WithBot α) where
  connected a b := by
    cases a <;> cases b
    right; left; rfl
    left; apply WithBot.LT.bot
    right; right; apply WithBot.LT.bot
    rename_i a b
    rcases lt_connected a b with h | h | h
    left; apply WithBot.LT.of; assumption
    right; left; congr
    right; right; apply WithBot.LT.of; assumption

public instance [LE α] : IsLawfulBot (WithBot α) where
  bot_le _ := WithBot.LE.bot
public instance [LE α] : IsLawfulTop (WithTop α) where
  le_top _ := WithTop.LE.top
