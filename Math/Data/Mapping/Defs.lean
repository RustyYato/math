module

import Math.Tactic.Basic
public import Math.Data.Set.Defs

@[expose] section

namespace Math

/-- a mapping is a "function" which relates `inputs` `α` to `outputs` `β`,
  BUT doesn't require congruence of inputs, or that every input be mapped! -/
@[ext] public structure Mapping (α β: Sort*) where
  toHRel: α -> β -> Prop

namespace Mapping

section

variable {α β γ: Sort*}

public def ofFunc (f: α -> β) : Mapping α β where
  toHRel a b := f a = b

public def inverse (f: Mapping α β) : Mapping β α where
  toHRel b a := f.toHRel a b

public def comp (f: Mapping β γ) (g: Mapping α β) : Mapping α γ where
  toHRel a c := ∃b, f.toHRel b c ∧ g.toHRel a b

public def strongComp (f: Mapping β γ) (g: Mapping α β) : Mapping α γ where
  toHRel a c := ∀b, g.toHRel a b -> f.toHRel b c

public def IsFunction (f: Mapping α β) : Prop := ∀a b₀ b₁, f.toHRel a b₀ -> f.toHRel a b₁ -> b₀ = b₁
public def IsInjective (f: Mapping α β) : Prop := ∀a₀ a₁ b, f.toHRel a₀ b -> f.toHRel a₁ b -> a₀ = a₁
public def IsTotal (f: Mapping α β) : Prop := ∀a, ∃b, f.toHRel a b
public def IsSurjective (f: Mapping α β) : Prop := ∀b, ∃a, f.toHRel a b

public theorem IsFunction.ofFunc (f: α -> β) : (ofFunc f).IsFunction := by
  intro a b₀ b₁ h₀ h₁
  rw [←h₀, ←h₁]
public theorem IsTotal.ofFunc (f: α -> β) : (ofFunc f).IsTotal := by intro a; exists f a
public theorem IsInjective.ofFunc (f: α -> β) (hf: Function.Injective f) : (ofFunc f).IsInjective := by
  intro a₀ a₁ b h₀ h₁
  exact hf (h₀.trans h₁.symm)
public theorem IsSurjective.ofFunc (f: α -> β) (hf: Function.Surjective f) : (ofFunc f).IsSurjective := by
  intro b; apply hf

public theorem ofFunc_comp (f: β -> γ) (g: α -> β) : (ofFunc f).comp (ofFunc g) = ofFunc (f ∘ g) := by
  ext a c
  apply Iff.intro
  intro ⟨b, bc, ab⟩
  cases bc; cases ab; rfl
  intro h; exists g a
public theorem ofFunc_strongComp (f: β -> γ) (g: α -> β) : (ofFunc f).strongComp (ofFunc g) = ofFunc (f ∘ g) := by
  ext a c
  apply Iff.intro
  intro h; change _ = _; dsimp
  rw [h]; rfl
  rintro h b rfl; assumption

public structure IsBijection (f: Mapping α β) : Prop where
  isFunction: f.IsFunction
  isInjective: f.IsInjective
  isTotal: f.IsTotal
  isSurjective: f.IsSurjective

public theorem IsFunction.inverse (f: Mapping α β) (hf: f.IsFunction) : f.inverse.IsInjective := by
  intro b₀ b₁ a ; apply hf
public theorem IsInjective.inverse (f: Mapping α β) (hf: f.IsInjective) : f.inverse.IsFunction := by
  intro b₀ b₁ a ; apply hf
public theorem IsTotal.inverse (f: Mapping α β) (hf: f.IsTotal) : f.inverse.IsSurjective := by apply hf
public theorem IsSurjective.inverse (f: Mapping α β) (hf: f.IsSurjective) : f.inverse.IsTotal := by apply hf
public theorem IsBijection.inverse (f: Mapping α β) (hf: f.IsBijection) : f.inverse.IsBijection := by
  refine ⟨?_,?_,?_,?_⟩
  apply hf.isInjective.inverse
  apply hf.isFunction.inverse
  apply hf.isSurjective.inverse
  apply hf.isTotal.inverse

end

section

variable {α β γ: Type*}

public def domain (f: Mapping α β) : Set α where
  Mem a := ∃b, f.toHRel a b

public def range (f: Mapping α β) : Set β where
  Mem b := ∃a, f.toHRel a b

public theorem mem_domain {f: Mapping α β} : ∀{x}, x ∈ f.domain ↔ ∃b, f.toHRel x b := Iff.rfl
public theorem mem_range {f: Mapping α β} : ∀{x}, x ∈ f.range ↔ ∃a, f.toHRel a x := Iff.rfl

end

end Mapping
