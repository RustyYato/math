module

public import Math.Algebra.Semiring.Ideal.Defs
public import Math.Algebra.Semiring.Ideal.Lattice

import Math.Algebra.Semiring.Ideal.Basic
import Math.Algebra.Semiring.Ideal.Hom
import Math.Algebra.Semiring.Ideal.Lattice
import Math.Order.Zorn

namespace Math.Ideal

variable {R: Type*} [SemiringOps R] [IsSemiring R]

theorem exists_maximal_ideal (I: Ideal R) (hI: I < ⊤) : ∃i: Ideal R, I ⊆ i ∧ i < ⊤ ∧ ∀j: Ideal R, i < j -> j = ⊤ := by
  have ⟨M, hM⟩ := Zorn.partialorder_in (α := Ideal R) (Set.mk (fun i => I ≤ i ∧ i < ⊤)) ?_
  · refine ⟨M, ?_, ?_, ?_⟩
    · exact hM.left.left
    · exact hM.left.right
    · intro i hi
      apply Classical.byContradiction
      intro h
      have := (hM.right i ⟨(le_trans hM.left.left (le_of_lt hi)), ·⟩ (le_of_lt hi))
        (lt_of_le_of_ne (le_top _) h)
      exact lt_irrefl (this ▸ hi)
  · intro U hU Uchain
    have max (A B: Ideal R) (hA: A ∈ U) (hB: B ∈ U) : A ⊔ B ∈ U := by
      rcases Uchain.connected ⟨A, hA⟩ ⟨B, hB⟩ with h | h | h
      rwa [max_eq_right]
      cases h; rwa [max_eq_left]
      rwa [max_eq_left]
    by_cases hnU:U.Nonempty
    · obtain ⟨x, hx⟩ := hnU
      let m : Ideal R := {
        toSet := ⋃ U.image Set.coe
        mem_zero := by
          exists x; apply And.intro
          exists x
          apply mem_zero x
        mem_add := by
          rintro a b ⟨_, ⟨A, hA, rfl⟩, ha⟩ ⟨_, ⟨B, hB, rfl⟩, hb⟩
          replace ha : a ∈ A ⊔ B := by
            apply Ideal.sub_closure
            left; assumption
          replace hb : b ∈ A ⊔ B := by
            apply Ideal.sub_closure
            right; assumption
          exists (A ⊔ B: Ideal R); apply And.intro _
          apply mem_add (A ⊔ B) <;> assumption
          apply Set.mem_image'; apply max <;> assumption
        mem_mul_left := by
          rintro r a ⟨_, ⟨A, hA, rfl⟩, ha⟩
          exists A; apply And.intro
          apply Set.mem_image'; assumption
          apply mem_mul_left A; assumption
        mem_mul_right := by
          rintro r a ⟨_, ⟨A, hA, rfl⟩, ha⟩
          exists A; apply And.intro
          apply Set.mem_image'; assumption
          apply mem_mul_right A; assumption
      }
      refine ⟨m, ⟨?_, ?_⟩, ?_⟩
      · apply le_trans (hU _ hx).left
        show (x: Set _) ≤ (m: Set R)
        apply le_sSup; apply Set.mem_image'
        assumption
      · change m < ⊤
        apply lt_of_le_of_ne
        apply le_top
        intro h
        obtain ⟨_, ⟨i, hi, rfl⟩, not_proper⟩  : 1 ∈ m := by rw [h]; apply Set.mem_top
        apply ne_of_lt (hU _ hi).right
        ext r; apply Iff.intro (fun _ => True.intro)
        intro; rw [←mul_one r]; apply mem_mul_left
        assumption
      · dsimp; intro i hi
        show (i: Set _) ≤ (m: Set R)
        apply le_sSup; apply Set.mem_image'
        assumption
    · rw [Set.not_nonempty] at hnU
      subst U
      exists I; apply And.intro
      apply And.intro (le_refl _) hI
      nofun

public noncomputable def maximal (I: Ideal R) : Ideal R :=
  open Classical in
  if hI:I < ⊤ then
    Classical.choose (exists_maximal_ideal I hI)
  else
    ⊤

public theorem le_maximal (I: Ideal R) : I ≤ I.maximal := by
  unfold maximal; split
  · apply (Classical.choose_spec (exists_maximal_ideal I _)).left; assumption
  · apply le_top

public theorem maximal_proper (I: Ideal R) (hI: I < ⊤) : I.maximal < ⊤ := by
  unfold maximal
  rw [dite_eq_left hI]
  apply (Classical.choose_spec (exists_maximal_ideal I hI)).right.left

public theorem maximal_spec (I: Ideal R) : ∀i: Ideal R, I.maximal < i -> i = ⊤ := by
  unfold maximal; intro i hi
  split at hi; rename_i hI
  apply (Classical.choose_spec (exists_maximal_ideal I hI)).right.right; assumption
  nomatch not_le_of_lt hi (le_top _)
