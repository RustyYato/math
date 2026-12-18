module

public import Math.Data.Bijection.Defs
public import Math.Data.Set.Defs

import Math.Tactic.Basic

@[expose] section

namespace Math.Bijection

public def congr_option (f: Bijection α α') :  Bijection (Option α) (Option α') where
  toFun
  | .none => .none
  | .some x => .some (f x)
  injective := by
    intro a b h <;> cases a <;> cases b
    rfl
    contradiction
    contradiction
    rw [f.inj (Option.some.inj h)]
  surjective x := by
    cases x with
    | none =>
      exists .none
    | some x =>
      obtain ⟨y, rfl⟩ := f.surj x
      exists .some y

public def congr_sum (f: Bijection α α') (g: Bijection β β') :  Bijection (α ⊕ β) (α' ⊕ β') where
  toFun
  | .inl x => .inl (f x)
  | .inr x => .inr (g x)
  injective := by
    intro a b h <;> cases a <;> cases b <;> rename_i a b
    rw [f.inj (Sum.inl.inj h)]
    contradiction
    contradiction
    rw [g.inj (Sum.inr.inj h)]
  surjective x := by
    cases x with
    | inl x =>
      obtain ⟨y, rfl⟩ := f.surj x
      exists .inl y
    | inr x =>
      obtain ⟨y, rfl⟩ := g.surj x
      exists .inr y

public def congr_prod (f: Bijection α α') (g: Bijection β β') :  Bijection (α × β) (α' × β') where
  toFun x := (f x.1, g x.2)
  injective := by
    intro a b h
    have ⟨h₀, h₁⟩ := Prod.mk.inj h
    ext; exact f.inj h₀
    exact g.inj h₁
  surjective x := by
    obtain ⟨x, y⟩ := x
    obtain ⟨x, rfl⟩ := f.surj x
    obtain ⟨y, rfl⟩ := g.surj y
    exists (x, y)

public def congr_sigma {α α': Type*} {β: α-> Type*}   {β': α'-> Type*}
  (f: Bijection α α')
  (g: ∀a, Bijection (β a) (β' (f a))) : Bijection (Σi, β i) (Σi, β' i) where
  toFun x := ⟨_, g x.1 x.2⟩
  injective := by
    intro ⟨a₀, b₀⟩ ⟨a₁, b₁⟩ h
    cases f.inj (Sigma.mk.inj h).left
    cases (g _).inj (eq_of_heq (Sigma.mk.inj h).right)
    rfl
  surjective := by
    intro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := f.surj a
    obtain ⟨b, rfl⟩ := (g _).surj b
    exists ⟨a, b⟩

public def range (f: α ↪ β) : Bijection α (Set.range f) where
  toFun a := {
    val := f a
    property := Set.mem_range'
  }
  injective {a b} h := f.inj (Subtype.mk.inj h)
  surjective
  | ⟨x, hx⟩ => by
    obtain ⟨x, rfl⟩ := hx
    exists x
