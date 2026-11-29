module

public import Math.Data.Bijection.Defs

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
