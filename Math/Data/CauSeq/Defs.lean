module

public import Math.Algebra.Norm.Defs
public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Semiring.Order.Defs
public import Math.Algebra.Module.Defs.Basic

import Math.Algebra.Norm.Lemmas
import Math.Algebra.Field.Defs.Lemmas
public import Math.Algebra.Semifield.Order.Lemmas

namespace Math

@[expose] public def Eventually (P: ℕ -> Prop) : Prop :=
  ∃k, ∀i, k ≤ i -> P i
@[expose] public def Eventually₂ (P: ℕ -> ℕ -> Prop) : Prop :=
  ∃k, ∀i j, k ≤ i -> k ≤ j -> P i j

public theorem Eventually₂.merge (h: Eventually₂ P) (g: Eventually₂ Q) :
  Eventually₂ fun i j => P i j ∧ Q i j := by
  obtain ⟨k₀, h₀⟩ := h
  obtain ⟨k₁, h₁⟩ := g
  exists k₀ ⊔ k₁
  intro i j hi hj
  apply And.intro
  apply h₀; apply le_trans _ hi; apply left_le_max
  apply le_trans _ hj; apply left_le_max
  apply h₁; apply le_trans _ hi; apply right_le_max
  apply le_trans _ hj; apply right_le_max

@[expose] public def IsCauchyEq
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]
  (f g: ℕ -> V) : Prop := ∀ε: 𝕂, 0 < ε -> Eventually₂ fun i j => ‖f i - g j‖ < ε

public structure CauchySeq
  (V 𝕂: Type*)
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] where
  toSeq: ℕ -> V
  isCauchy: IsCauchyEq toSeq toSeq

namespace CauchySeq

variable
  {V 𝕂: Type*}
  [AddGroupOps V] [IsAddGroup V] [IsAddComm V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂] [IsZeroLEOne 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V] [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V]

public abbrev toFun : CauchySeq V 𝕂 -> ℕ -> V := toSeq
public instance : Funlike (CauchySeq V 𝕂) ℕ V where

public theorem IsCauchy (a: CauchySeq V 𝕂): IsCauchyEq a a := a.isCauchy

public instance instSetoid : Setoid (CauchySeq V 𝕂) where
  r a b := IsCauchyEq a b
  iseqv := {
    refl := isCauchy
    symm {a b} h := by
      intro ε ε_pos
      have ⟨k, hk⟩ := h ε ε_pos
      exists k; intro i j hi hj
      rw [norm_sub_comm]
      apply hk <;> assumption
    trans {a b c} ab bc := by
      intro ε ε_pos
      have hb := b.IsCauchy _ (pos_half ε_pos)
      replace ab := ab _ (pos_half (pos_half ε_pos))
      replace bc := bc _ (pos_half (pos_half ε_pos))
      have ⟨k, hk⟩ := ab.merge (bc.merge hb)
      exists k; intro i j hi hj
      replace ⟨ab, bc, hb⟩ := hk i j hi hj; clear hk
      rw [←half_add_half ε,
        ←add_zero (a i), ←neg_add_cancel (b j),
        ←add_zero (-b j + b j), ←neg_add_cancel (b i),
        ←add_assoc (a i), ←add_assoc (a i),
        add_assoc (_ + _), ←add_assoc (b j),
        add_sub_assoc, add_sub_assoc]
      rw [←add_assoc (_ + _), ←sub_eq_add_neg, ←sub_eq_add_neg]
      rw (occs := [1]) [←half_add_half (ε /? (2: ℕ))]
      rw [add_right_comm]
      apply lt_of_le_of_lt
      apply norm_add_le_add_norm
      apply add_lt_add
      apply lt_of_le_of_lt
      apply norm_add_le_add_norm
      apply add_lt_add
      assumption
      assumption
      rwa [norm_sub_comm]
  }

@[refl] public theorem refl (a: CauchySeq V 𝕂) : a ≈ a := instSetoid.refl _
@[symm] public theorem symm {a b: CauchySeq V 𝕂} : a ≈ b -> b ≈ a := instSetoid.symm
public theorem trans {a b: CauchySeq V 𝕂} : a ≈ b -> b ≈ c -> a ≈ c := instSetoid.trans
