module

public import Math.Data.Equiv.Defs
public import Math.Data.Embedding.Defs

import Math.Data.Equiv.Ext
import Math.Data.Bijection.Defs

import Math.Data.Equiv.Ext

import Math.Logic.UniqueChoice
import Math.Tactic.Basic
import Math.Data.Set.Basic
import Math.Order.Set

namespace Math

open Classical.UniqueChoice

variable [LEM] {α: Type u} {β: Type v} (f: α ↪ β) (g: β ↪ α)

def preCset : Nat -> Set α
| 0 => (Set.range g)ᶜ
| n + 1 => (preCset n).image (g ∘ f)

def Cset : Set α := ⨆i: ℕ, preCset f g i

theorem mem_range_g (h: a ∉ Cset f g) : exists_unique fun b => g b = a := by
  unfold Cset at h
  simp only [Set.mem_iSup, not_exists] at h
  replace h := h 0
  simp only [preCset, Set.mem_scompl, Set.mem_range, not_exists, LEM.not_forall,
    LEM.not_not] at h
  obtain ⟨i, hi⟩ := h
  exists i
  apply And.intro hi
  intro b hb
  rw [←hb] at hi
  exact inj g hi

omit [LEM] in
theorem mem_Cset_image (h: a ∈ Cset f g) : g (f a) ∈ Cset f g := by
  simp [Cset] at *
  obtain ⟨i, hi⟩ := h
  exists i + 1
  apply Set.mem_image'
  assumption

private noncomputable def bij (f: α ↪ β) (g: β ↪ α) (a: α) : β :=
  if h:a ∈ Cset f g then
    f a
  else
    Classical.unique_choose (mem_range_g f g h)

noncomputable def cantor_bernstein_schröder : Bijection α β := by
  let C := Set.iSup (fun i: ℕ => preCset f g i)
  refine { toFun := bij f g, injective := ?_, surjective := ?_ }
  · intro a₀ a₁ h
    unfold bij at h
    split at h <;> split at h <;> rename_i h₀ h₁
    · exact f.inj h
    · exfalso
      have := Classical.unique_choose_spec (mem_range_g _ _ h₁)
      rw [←h] at this
      clear h
      rw [←this] at h₁
      apply h₁
      apply mem_Cset_image
      assumption
    · exfalso
      have := Classical.unique_choose_spec (mem_range_g _ _ h₀)
      rw [h] at this
      clear h
      rw [←this] at h₀
      apply h₀
      apply mem_Cset_image
      assumption
    · have g₀ := Classical.unique_choose_spec (mem_range_g _ _ h₀)
      have g₁ := Classical.unique_choose_spec (mem_range_g _ _ h₁)
      rwa [←h, g₀] at g₁
  · intro b
    let a := g b
    rcases em (a ∈ Cset f g) with h | h
    · simp [Cset] at h
      obtain ⟨i, hi⟩ := h
      cases i with
      | zero =>
        simp [preCset] at hi
        nomatch hi b rfl
      | succ i =>
        simp [preCset] at hi
        obtain ⟨a', ha', h⟩ := hi
        cases inj g h
        clear a h
        exists a'
        unfold bij
        rw [dite_eq_left]
        simp [Cset]
        exists i
    · exists a
      unfold bij
      rw [dite_eq_right h]
      apply inj g
      rw [Classical.unique_choose_spec (mem_range_g _ _ h)]

public noncomputable def Equiv.antisymm : α ≃ β := Equiv.ofBij (cantor_bernstein_schröder f g)
