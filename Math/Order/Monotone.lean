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

public theorem IsStrictMonotone.lt_iff_lt
  [LE α] [LE β] [LT α] [LT β] [IsLinearOrder α] [IsPreorder β]
  {f: α -> β} (mono: IsStrictMonotone f) : ∀{a b}, f a < f b ↔ a < b := by
  intro a b
  simp only [lt_iff_le_and_not_ge, mono.le_iff_le]

public theorem IsStrictMonotone.inj
  [LE α] [LT α] [LE β] [LT β] [IsLinearOrder α] [IsPreorder β]
  {f: α -> β} (hf: IsStrictMonotone f) : Function.Injective f := by
  intro a b h
  rcases lt_connected a b with g | g | g
  · nomatch lt_irrefl (h ▸ hf _ _ g)
  · assumption
  · nomatch lt_irrefl (h ▸ hf _ _ g)

public theorem IsStictMonotone.of_lt_succ
  [LE α] [LT α] [IsPreorder α]
  (f: ℕ -> α) (hf: ∀i, f i < f (i + 1)) : IsStrictMonotone f := by
  intro i j h
  induction j with
  | zero => contradiction
  | succ j ih =>
    rw [Nat.lt_succ_iff] at h
    cases j with
    | zero =>
      cases Nat.le_zero.mp h
      apply hf 0
    | succ j =>
      cases Nat.lt_or_eq_of_le h
      apply flip lt_trans
      apply hf
      apply ih
      assumption
      subst i
      apply hf
