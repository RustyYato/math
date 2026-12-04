module

public import Math.Order.Defs

namespace Math

@[expose] section

public def IsMonotone [LE α] [LE β] (f: α -> β) : Prop := ∀a b, a ≤ b -> f a ≤ f b
public def IsAntitone [LE α] [LE β] (f: α -> β) : Prop := ∀a b, a ≤ b -> f b ≤ f a

public def IsStrictMonotone [LT α] [LT β] (f: α -> β) : Prop := ∀a b, a < b -> f a < f b
public def IsStrictAntitone [LT α] [LT β] (f: α -> β) : Prop := ∀a b, a < b -> f b < f a

public theorem IsMonotone.dual [LE α] [LE β] (f: α -> β) : IsMonotone f -> IsMonotone (OrderOpp.mk ∘ f ∘ OrderOpp.get) := by
  intro m a b h
  dsimp
  show f b.get ≤ f a.get
  apply m
  assumption

public theorem IsStrictMonotone.IsMonotone
  [LE α] [LE β] [LT α] [LT β] [IsPartialOrder α] [IsPreorder β]
  [ExcludedMiddleLE α]
  {f: α -> β} (mono: IsStrictMonotone f) : IsMonotone f := by
  intro a b h
  rcases lt_or_eq_of_le h with h | h
  apply le_of_lt; apply mono; assumption
  rw [h]

public theorem IsStrictAntitone.IsAntitone
  [LE α] [LE β] [LT α] [LT β] [IsPartialOrder α] [IsPreorder β]
  [ExcludedMiddleLE α]
  {f: α -> β} (mono: IsStrictAntitone f) : IsAntitone f := by
  intro a b h
  rcases lt_or_eq_of_le h with h | h
  apply le_of_lt; apply mono; assumption
  rw [h]

public theorem IsStrictMonotone.le_iff_le
  [LE α] [LE β] [LT α] [LT β] [IsLinearOrder α] [IsPreorder β]
  {f: α -> β} (mono: IsStrictMonotone f) : ∀{a b}, f a ≤ f b ↔ a ≤ b := by
  intro a b
  apply Iff.intro
  intro hx
  rcases lt_connected a b with h | h | h
  · apply le_of_lt; assumption
  · rw [h]
  · nomatch not_ge_of_lt (mono _ _ h) hx
  apply mono.IsMonotone
