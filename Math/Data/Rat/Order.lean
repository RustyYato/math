module

public import Math.Data.Rat.Defs
public import Math.Order.Defs
public import Math.Algebra.Semiring.Order.Defs
public import Math.Algebra.Monoid.Char

import Math.Algebra.Semiring.Order.Lemmas
import Math.Algebra.Semiring.Hom
import Math.Algebra.Semiring.Char

namespace Math

namespace Fraction

public instance : LE Fraction where
  le a b := a.num * b.den ≤ b.num * a.den
public instance : LT Fraction where
  lt a b := a.num * b.den < b.num * a.den

public instance : IsPreorder Fraction where
  lt_iff_le_and_not_ge {a b} := by
    show (_ * _: ℤ) < _ ↔ (_ * _: ℤ) ≤ _ ∧ ¬(_ * _: ℤ) ≤ _
    apply lt_iff_le_and_not_ge
  refl _ := le_refl (α := ℤ) _
  htrans {a b c} := by
    show (_ * _: ℤ) ≤ _ -> (_ * _: ℤ) ≤ _ -> (_ * _: ℤ) ≤ _
    intro h g
    replace h := Int.mul_le_mul_of_nonneg_right h (c := c.den) (Int.natCast_nonneg _)
    replace g := Int.mul_le_mul_of_nonneg_right g (c := a.den) (Int.natCast_nonneg _)
    rw [mul_right_comm b.num] at g
    replace h := le_trans h g; clear g
    rw [mul_right_comm, mul_right_comm c.num] at h
    apply Int.le_of_mul_le_mul_right h
    apply Int.natCast_pos.mpr
    exact b.den_pos

end Fraction

namespace Rational

public instance : LE ℚ where
  le a b := a.rep ≤ b.rep
public instance : LT ℚ where
  lt a b := a.rep < b.rep

public instance : IsLinearOrder ℚ where
  lt_iff_le_and_not_ge := lt_iff_le_and_not_ge (α := Fraction)
  refl _ := le_refl (α := Fraction) _
  htrans := le_trans (α := Fraction)
  antisymm a b ha hb := by
    have := le_antisymm (α := ℤ) ha hb
    apply rep_inj
    apply Fraction.is_reduced_spec
    exact a.reduced
    exact b.reduced
    assumption
  connected a b := by
    rcases lt_connected (a.num * b.den) (b.num * a.den) with h | h | h
    · left; assumption
    · right; left
      apply rep_inj
      apply Fraction.is_reduced_spec
      exact a.reduced
      exact b.reduced
      assumption
    · right; right; assumption

public instance : Max ℚ := maxOfLe
public instance : Min ℚ := minOfLe

protected theorem min_eq (a b: ℚ) : a ⊓ b = if a ≤ b then a else b := rfl
protected theorem max_eq (a b: ℚ) : a ⊔ b = if a ≤ b then b else a := rfl

public instance : IsLattice ℚ where
  left_le_max {_ _} := by
    rw [Rational.max_eq]; split; assumption
    rfl
  right_le_max {_ _} := by
    rw [Rational.max_eq]; split; rfl
    apply le_of_lt; apply not_le.mp
    assumption
  max_le _ _ := by
    rw [Rational.max_eq]; split <;> assumption
  min_le_left {_ _} := by
    rw [Rational.min_eq]; split; rfl
    apply le_of_lt; apply not_le.mp
    assumption
  min_le_right {_ _} := by
    rw [Rational.min_eq]; split; assumption
    rfl
  le_min _ _ := by
    rw [Rational.min_eq]; split <;> assumption

theorem congr_nonneg (a b: Fraction) (h: a ≈ b) : 0 ≤ a.num -> 0 ≤ b.num := by
  intro ha
  replace h : _ = _ := h
  obtain ⟨a, da, da_pos⟩ := a
  obtain ⟨b, db, db_pos⟩ := b
  dsimp at  *
  match a, da, db, b with
  | .ofNat _, da + 1, db + 1, .ofNat _ =>
  apply Int.natCast_nonneg

theorem le_iff_nonneg_sub (a b: ℚ) : a ≤ b ↔ 0 ≤ b - a := by
  show (_ * _: ℤ) ≤ _ ↔ (_ * _: ℤ) ≤ _
  rw [←Int.sub_nonneg, ←Int.sub_nonneg (a := _ * _)]
  rw [←Fraction.sub_num, ←Fraction.sub_num]; symm
  apply Iff.intro
  apply congr_nonneg
  apply exact; rw [←mk_sub b.rep, mk_rep, mk_rep,
    ←mk_sub, mk_rep, mk_rep, sub_zero]
  apply congr_nonneg
  apply exact; rw [←mk_sub, ←mk_sub, mk_rep, mk_rep,
    mk_rep, mk_rep, sub_zero]

public theorem mk_le (a b: Fraction) : (mk a ≤ mk b) = (a ≤ b) := by
  simp; show (_ * _: ℤ) ≤ _ ↔ (_ * _: ℤ) ≤ _
  rw [←Int.sub_nonneg, ←Int.sub_nonneg (a := _ * _)]
  rw [←Fraction.sub_num, ←Fraction.sub_num]
  apply Iff.intro
  apply congr_nonneg
  apply exact; rw [←mk_sub, mk_rep, mk_rep, mk_sub]
  apply congr_nonneg
  apply exact; rw [←mk_sub, ←mk_sub, mk_rep, mk_rep]

public theorem mk_lt (a b: Fraction) : (mk a < mk b) = (a < b) := by
  rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge]
  simp [mk_le]

public theorem exists_nat_ge (q: ℚ) : ∃n: ℕ, q ≤ n := by
  exists q.num.natAbs
  show (_  * _: ℤ) ≤ _
  show q.num * 1 ≤ q.num.natAbs * q.den
  rw [mul_one]
  apply le_trans Int.le_natAbs
  rw [←Int.natCast_mul, Int.ofNat_le]
  match q.den, q.den_pos with
  | _ + 1, _ =>
  apply Nat.le_mul_of_pos_right
  apply Nat.zero_lt_succ

theorem mul_nonneg (a b: ℚ) : 0 ≤ a -> 0 ≤ b -> 0 ≤ a * b := by
  intro ha hb
  induction a with | mk a =>
  induction b with | mk b =>
  simp [mk_le, mk_zero] at *
  show (_: ℤ) ≤ _; simp
  replace ha : (_: ℤ) ≤ _ := ha
  replace hb : (_: ℤ) ≤ _ := hb
  simp at ha hb
  apply Math.mul_nonneg <;> assumption

theorem mul_le_mul_of_nonneg_left {a b : ℚ} (h: a ≤ b) (c : ℚ) (hc: 0 ≤ c): c * a ≤ c * b := by
  rw [le_iff_nonneg_sub, ←mul_sub]
  apply mul_nonneg; assumption
  rwa [←le_iff_nonneg_sub]

public instance : IsZeroLEOne ℚ where
  zero_le_one := by decide
public instance : IsStrictOrderedSemiring ℚ where
  mul_pos {a b} ha hb := by
    apply lt_of_le_of_ne
    apply mul_nonneg <;> (exact le_of_lt (by assumption))
    intro h; rcases of_mul_eq_zero h.symm with h | h
    rw [h] at ha; contradiction
    rw [h] at hb; contradiction
  add_le_add_left {a b} ha k := by
    rwa [le_iff_nonneg_sub, sub_eq_add_neg, ←neg_add_neg, add_comm_add,
      add_neg_cancel, zero_add, ←sub_eq_add_neg, ←le_iff_nonneg_sub]
  mul_le_mul_of_nonneg_left := mul_le_mul_of_nonneg_left
  mul_le_mul_of_nonneg_right {a b} h {c} hc := by
    iterate 2 rw [mul_comm _ c]
    exact mul_le_mul_of_nonneg_left h _ hc
public instance : IsOrderedCancelAddCommMonoid ℚ where
  le_of_add_le_add_left {k a b} h := by
    rwa [le_iff_nonneg_sub, sub_eq_add_neg, ←neg_add_neg,
      add_comm_add, add_neg_cancel, zero_add,
      ←sub_eq_add_neg, ←le_iff_nonneg_sub] at h

public instance : HasChar ℚ 0 :=
  HasChar.of_ring_emb (α := ℕ) {
      toRingHom := RingHom.natCast
      injective := by
        intro a b g
        replace g : (a: ℚ) = b := g
        rcases lt_connected a b with h | h | h
        · have := (natCast_lt_natCast (α := ℚ) _ _).mpr h
          rw [g] at this
          nomatch lt_irrefl this
        · assumption
        · have := (natCast_lt_natCast (α := ℚ) _ _).mpr h
          rw [g] at this
          nomatch lt_irrefl this
  }

end Rational
