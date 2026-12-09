module

public import Math.Data.CauchyComplex.Defs
public import Math.Data.Complex.Defs

import Math.Algebra.Field.Order.Lemmas
import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Norm.Lemmas

namespace Math

namespace CauchyComplex

theorem congr_real (a b: CauchySeq (RsqrtD ℚ (-1: ℚ)) ℚ) (h: a ≈ b) :
  IsCauchyEq (fun i => (a i).real) (fun i => (b i).real) := by
  intro ε ε_pos; have ⟨k, hk⟩ := h _ ε_pos; exists k; intro i j hi hj; replace hk := hk i j hi hj
  dsimp at *
  apply lt_of_le_of_lt _ hk
  apply le_add_right
  apply nonneg_norm

theorem congr_imag (a b: CauchySeq (RsqrtD ℚ (-1: ℚ)) ℚ) (h: a ≈ b) :
  IsCauchyEq (fun i => (a i).imag) (fun i => (b i).imag) := by
  intro ε ε_pos; have ⟨k, hk⟩ := h _ ε_pos; exists k; intro i j hi hj; replace hk := hk i j hi hj
  dsimp at *
  apply lt_of_le_of_lt _ hk
  apply le_add_left
  apply nonneg_norm

abbrev mk' : ℚ -> ℚ -> RsqrtD ℚ (-1: ℚ) := RsqrtD.mk

theorem congr_mk (a b c d: CauchySeq ℚ ℚ) (ac: a ≈ c) (bd: b ≈ d) :
  IsCauchyEq (fun i => mk' (a i) (b i)) (fun i => mk' (c i) (d i)) := by
  intro ε ε_pos
  have ⟨k, hk⟩ := (ac _ (pos_half ε_pos)).merge (bd _ (pos_half ε_pos))
  exists k; intro i j hi hj; replace ⟨ac, bd⟩ := hk i j hi hj; clear hk
  dsimp at *
  rw [←half_add_half ε]; apply add_lt_add <;> assumption

public def real : CauchyComplex →+ ℝ where
  toFun a := a.toCauchy.lift (fun s => Real.ofCauchy (CauchySeq.Completion.mk {
    toSeq i := (s i).real
    isCauchy := by apply congr_real; rfl
  })) <| by intro a b h; congr 1; apply CauchySeq.Completion.sound; apply congr_real; assumption
  map_zero := rfl
  map_add a b := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    induction a
    induction b
    rfl

public def imag : CauchyComplex →+ ℝ where
  toFun a := a.toCauchy.lift (fun s => Real.ofCauchy (CauchySeq.Completion.mk {
    toSeq i := (s i).imag
    isCauchy := by apply congr_imag; rfl
  })) <| by intro a b h; congr 1; apply CauchySeq.Completion.sound; apply congr_imag; assumption
  map_zero := rfl
  map_add a b := by
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    induction a
    induction b
    rfl

public def mk : (ℝ × ℝ) →+ CauchyComplex where
  toFun r := r.1.toCauchy.lift₂ (fun a b => ⟨CauchySeq.Completion.mk {
    toSeq i := mk' (a i) (b i)
    isCauchy := by apply congr_mk <;> rfl
  }⟩) (by
    intro a b c d ac bd; congr 1; apply CauchySeq.Completion.sound
    apply congr_mk <;> assumption) r.2.toCauchy
  map_zero := rfl
  map_add a b := by
    obtain ⟨⟨c⟩, ⟨d⟩⟩ := b
    obtain ⟨⟨a⟩, ⟨b⟩⟩ := a
    induction a with | _ a =>
    induction b with | _ b =>
    induction c with | _ c =>
    induction d with | _ d =>
    rfl

@[simp] public theorem mk_real_imag (c: CauchyComplex) : mk (c.real, c.imag) = c := by
  obtain ⟨c⟩ := c
  induction c; rfl
@[simp] public theorem mk_real (a: ℝ × ℝ) : (mk a).real = a.1 := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := a
  induction a
  induction b; rfl
@[simp] public theorem mk_imag (a: ℝ × ℝ) : (mk a).imag = a.2 := by
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := a
  induction a
  induction b; rfl

@[ext] theorem ext (a b: CauchyComplex) (real: a.real = b.real) (imag: a.imag = b.imag) : a = b := by
  rw [←mk_real_imag a, ←mk_real_imag b]; congr

public def equiv : CauchyComplex ≃+* ℂ where
  toFun c := ⟨c.real, c.imag⟩
  invFun c := mk (c.real, c.imag)
  leftInv c := by simp
  rightInv c := by simp
  map_zero := rfl
  map_one := rfl
  map_add a b := by
    simp [map_add]
    rfl
  map_mul a b := by
    obtain ⟨⟨a⟩⟩ := a
    obtain ⟨⟨b⟩⟩ := b
    induction a
    induction b
    rfl

@[simp] public theorem equiv_mk (a: ℝ × ℝ) : equiv (mk a) = ⟨a.1, a.2⟩ := by
  show (⟨_, _⟩: ℂ) = _
  simp
@[simp] public theorem equiv_symm_mk (c: ℂ) : equiv.symm c = mk (c.real, c.imag) := by rfl

@[simp] public theorem mul_eq (a b: CauchyComplex) : a * b = mk (a.real * b.real - a.imag * b.imag, a.real * b.imag + a.imag * b.real) := by
  apply equiv.inj
  simp [map_mul]
  ext <;> simp
  · show real a * real b + (-1: ℚ) • imag a * imag b = _
    rw [neg_smul, one_smul, ←neg_mul_left, sub_eq_add_neg]
  · rfl

end CauchyComplex
