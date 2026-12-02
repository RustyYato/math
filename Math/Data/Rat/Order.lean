module

public import Math.Data.Rat.Defs
public import Math.Order.Defs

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

theorem congr_nonneg (a b: Fraction) (h: a ≈ b) : 0 ≤ a.num -> 0 ≤ b.num := by
  intro ha
  replace h : _ = _ := h
  obtain ⟨a, da, da_pos⟩ := a
  obtain ⟨b, db, db_pos⟩ := b
  dsimp at  *
  match a, da, db, b with
  | .ofNat _, da + 1, db + 1, .ofNat _ =>
  apply Int.natCast_nonneg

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

end Rational
