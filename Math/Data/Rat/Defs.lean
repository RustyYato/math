module

public import Math.Algebra.Field.Defs.Basic
public import Math.Data.Nat.Gcd

namespace Math

-- a fraction is a non-reduced rational
public structure Fraction where
  num: ℤ
  den: ℕ
  den_pos: 0 < den

public structure Rational extends Fraction where
  ofFract ::
  reduced: Math.Nat.gcd num.natAbs den = 1

notation "ℚ" => Rational

namespace Fraction

public theorem den_ne_zero (f: Fraction) : f.den ≠ 0 :=
  Ne.symm (Nat.ne_of_lt f.den_pos)

public theorem den_ne_zero' (f: Fraction) : (f.den: ℤ) ≠ 0 := by
  intro h; exact f.den_ne_zero (Int.natCast_inj.mp h)

end Fraction

namespace Rational

theorem Int.natCast_dvd_natCast {m n : ℕ} : (m: ℤ) ∣ n ↔ m ∣ n := by
  apply Iff.intro
  · intro ⟨k, h⟩
    exists k.natAbs
    match m with
    | 0 =>
      rw [Int.natCast_zero, Int.zero_mul] at h
      cases h; rw [Nat.zero_mul]
    | m + 1 =>
    apply Int.natCast_inj.mp
    rw [Int.natCast_mul, h]
    congr
    refine Int.eq_natAbs_of_nonneg ?_
    apply Int.le_of_not_gt
    intro g; replace g : k < 0 := g
    match k with
    | .negSucc k =>
    clear g
    contradiction
  · intro ⟨k, h⟩
    exists k
    subst h; rw [Int.natCast_mul]

public def mk (q: Fraction) : ℚ :=
  let r := Nat.gcd q.num.natAbs q.den
  {
    num := q.num / r
    den := q.den / r
    den_pos := by
      apply Nat.div_pos
      apply Nat.le_of_dvd
      exact q.den_pos
      apply Nat.gcd_dvd_right
      apply Nat.gcd_pos_of_right
      exact q.den_pos
    reduced := by
      apply of_mul_right₀ (k := r)
      apply Nat.ne_zero_of_lt
      apply Nat.gcd_pos_of_right
      exact q.den_pos
      rw [Nat.one_mul, ←Nat.gcd_mul]
      rw (occs := [2]) [←Int.natAbs_natCast r]
      rw [←Int.natAbs_mul, Int.ediv_mul_cancel,
        Nat.div_mul_cancel]
      apply Nat.gcd_dvd_right
      apply Int.dvd_trans
      apply Int.natCast_dvd_natCast.mpr
      apply Nat.gcd_dvd_left
      exact Int.natAbs_dvd_self
  }

end Rational
