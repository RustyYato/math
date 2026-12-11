module

public import Math.Data.CauSeq.Exp

import Math.Data.Nat.Factorial
import Math.Data.Finite.Algebra.GroupAction
import Math.Data.Finite.Algebra.GroupWithZero
import Math.Data.Finite.Algebra.Hom
import Math.Data.Finite.Algebra.Norm
import Math.Data.Finite.Algebra.Order
import Math.Data.Finite.Algebra.Semiring
import Math.Data.Finite.Algebra.Distrib
import Math.Data.RSqrtD.Char
import Math.Algebra.Semiring.Char
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Norm.Lemmas
import Math.Algebra.Group.Action.Defs.Basic
import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Algebra.Defs.Basic
import Math.Algebra.Semifield.Order.Archimedean

namespace Math.CauchySeq.Completion

variable
  {V 𝕂: Type*}
  [FieldOps V] [IsField V]
  [FieldOps 𝕂] [IsField 𝕂]
  [LE 𝕂] [LT 𝕂] [IsLinearOrder 𝕂]
  [IsStrictOrderedSemiring 𝕂]
  [IsOrderedCancelAddCommMonoid 𝕂]
  [Norm 𝕂 𝕂] [IsLawfulRealAbsoluteValue 𝕂]
  [Norm V 𝕂] [SMul 𝕂 V]
  [IsLawfulNorm V 𝕂]
  [IsModule 𝕂 V] [IsLawfulSubInvNorm V 𝕂]
  [HasChar V 0] [HasChar 𝕂 0] [IsLawfulNormOne V 𝕂]
  [IsArchimedean 𝕂] [Max 𝕂] [IsSupSemilattice 𝕂]

@[simp] public theorem exp_zero : exp (V := V) 0 = 1 := by
  show exp (mk 0) = mk 1; rw [exp_mk]; apply sound
  apply eventually_pointwise
  intro ε ε_pos
  show Eventually fun i => ‖expApprox (V := V) 0 i - 1‖ < ε
  exists 1; intro i hi; cases i with
  | zero => contradiction
  | succ i =>
  clear hi; unfold expApprox
  rw [sum_succ, sum_const' _ 0, smul_zero]
  simp [pown_zero, one_div?, Nat.fact, natCast_one]
  rwa [one_inv?, add_zero, sub_self, norm_zero]
  intro i; dsimp
  rw [pown_succ, mul_zero, zero_div?]
