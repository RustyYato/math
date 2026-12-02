module

public import Math.Algebra.Field.Defs.Basic
public import Math.Data.Nat.Gcd

namespace Math

theorem Int.natCast_dvd_natCast {m n : ℕ} : (m: ℤ) ∣ ↑n ↔ m ∣ n := by
  rw (occs := [2]) [←Int.natAbs_natCast m, ←Int.natAbs_natCast n]
  rw [Int.natAbs_dvd_natAbs]

def Int.gcd (a b: ℤ) : ℕ :=
  Nat.gcd a.natAbs b.natAbs
theorem Int.dvd_gcd_mul_gcd_iff_dvd_mul {k n m : ℤ} : k ∣ gcd k n * gcd k m ↔ k ∣ n * m := by
  unfold Int.gcd
  rw [←Int.natCast_mul, ←Int.natAbs_dvd,
    Int.natCast_dvd_natCast,
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul,
    ←Int.natAbs_mul, Int.natAbs_dvd_natAbs]
theorem Int.gcd_comm (a b: ℤ) : Int.gcd a b = Int.gcd b a :=
  Nat.gcd_comm a.natAbs b.natAbs

-- a fraction is a non-reduced rational
@[ext] public structure Fraction where
  num: ℤ
  den: ℕ
  den_pos: 0 < den

public structure Rational extends rep: Fraction where
  ofFract :: reduced: Math.Nat.gcd num.natAbs den = 1

notation "ℚ" => Rational

namespace Fraction

public theorem den_ne_zero (f: Fraction) : f.den ≠ 0 :=
  Ne.symm (Nat.ne_of_lt f.den_pos)

public theorem den_ne_zero' (f: Fraction) : (f.den: ℤ) ≠ 0 := by
  intro h; exact f.den_ne_zero (Int.natCast_inj.mp h)

public instance : Setoid Fraction where
  r a b := a.num * b.den = b.num * a.den
  iseqv := {
    refl a := rfl
    symm := Eq.symm
    trans {x y z} h g := by
      apply of_mul_right₀ (k := (y.den: ℤ))
      intro h; exact y.den_ne_zero' h
      rw [mul_assoc, mul_comm (z.den: ℤ), ←mul_assoc, h]
      rw [mul_assoc z.num, mul_comm (x.den: ℤ), ←mul_assoc, ←g]
      rw [mul_assoc, mul_assoc, mul_comm (z.den: ℤ)]
  }

@[refl] public theorem refl (a: Fraction) : a ≈ a := instSetoid.refl _
@[symm] public theorem symm {a b: Fraction} : a ≈ b -> b ≈ a := instSetoid.symm
public theorem trans {a b: Fraction} : a ≈ b -> b ≈ c -> a ≈ c := instSetoid.trans

@[expose] public def is_reduced (q: Fraction) : Prop :=
  Nat.gcd q.num.natAbs q.den = 1

public def reduce (q: Fraction) : Fraction :=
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
  }

public theorem reduce_is_reduced (q: Fraction) : q.reduce.is_reduced := by
  let r := Nat.gcd q.num.natAbs q.den
  unfold reduce is_reduced; dsimp
  show Nat.gcd (q.num / r).natAbs (q.den / r) = 1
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

public theorem reduce_spec (a: Fraction) : a.reduce ≈ a := by
  show _ = _; dsimp [reduce]
  rw [mul_comm, ←Int.mul_ediv_assoc, ←Int.mul_ediv_assoc, mul_comm]
  apply Int.natCast_dvd_natCast.mpr
  apply Nat.gcd_dvd_right
  apply Int.dvd_trans
  apply Int.natCast_dvd_natCast.mpr
  apply Nat.gcd_dvd_left
  apply Int.natAbs_dvd_self

public theorem is_reduced_spec (a b: Fraction) (ha: a.is_reduced) (hb: b.is_reduced) : a ≈ b -> a = b := by
  show _ = _ -> _
  intro h; unfold is_reduced at ha hb
  rw [←Int.natAbs_natCast a.den] at ha
  rw [←Int.natAbs_natCast b.den] at hb
  replace ha : Int.gcd _ _ = 1 := ha
  replace hb : Int.gcd _ _ = 1 := hb
  have h₀: (a.den: ℤ) ∣ a.num * b.den := by
    rw [h]; apply Int.dvd_mul_left
  have h₁: (b.den: ℤ) ∣ b.num * a.den := by
    rw [←h]; apply Int.dvd_mul_left
  rw [←Int.dvd_gcd_mul_gcd_iff_dvd_mul, Int.gcd_comm] at h₀ h₁
  rw [ha] at h₀; rw [hb] at h₁
  rw [Int.natCast_one, one_mul, Int.natCast_dvd_natCast] at h₀ h₁
  unfold Int.gcd at h₀ h₁
  rw [Int.natAbs_natCast, Int.natAbs_natCast] at h₀ h₁
  have : a.den = b.den := by
    apply Nat.dvd_antisymm
    apply Nat.dvd_trans h₀
    apply Nat.gcd_dvd_right
    apply Nat.dvd_trans h₁
    apply Nat.gcd_dvd_right
  rw [this] at h
  ext
  · apply of_mul_right₀ b.den_ne_zero'
    assumption
  · assumption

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

@[expose] public def mk (q: Fraction) : ℚ where
  rep := q.reduce
  reduced := q.reduce_is_reduced

public theorem sound {a b: Fraction} (h: a ≈ b) : mk a = mk b := by
  unfold mk; dsimp; congr 1
  apply Fraction.is_reduced_spec
  apply Fraction.reduce_is_reduced
  apply Fraction.reduce_is_reduced
  apply Fraction.trans (Fraction.reduce_spec _)
  apply Fraction.trans h; symm
  apply Fraction.reduce_spec

set_option linter.unusedVariables false in
@[elab_as_elim] public def hrecOn
  {motive: ℚ -> Sort*}
  (mk: ∀q, motive (mk q))
  (heq: ∀a b, a ≈ b -> mk a ≍ mk b)
  (q: ℚ) : motive q := cast (by
  congr; obtain ⟨q, hq⟩ := q
  dsimp; unfold Rational.mk
  dsimp; congr
  apply Fraction.is_reduced_spec
  apply Fraction.reduce_is_reduced
  assumption
  apply Fraction.reduce_spec) (mk q.rep)

@[elab_as_elim, induction_eliminator]
public theorem ind
  {motive: ℚ -> Prop}
  (mk: ∀q, motive (mk q))
  (q: ℚ) : motive q := by
  induction q using hrecOn with
  | mk a => apply mk
  | heq => apply Subsingleton.helim; congr 1; apply sound; assumption

public def lift (f: Fraction -> α) (_hf: ∀a b, a ≈ b -> f a = f b) (q: ℚ) : α :=
  f q.rep

@[simp] public theorem lift_mk (f: Fraction -> α) (hf) (q: Fraction) : lift f hf (mk q) = f q := by
  unfold lift; apply hf;
  apply Fraction.reduce_spec

public def lift₂ (f: Fraction -> Fraction -> α) (_hf: ∀a b c d, a ≈ c -> b ≈ d -> f a b = f c d) (a b: ℚ) : α :=
  f a.rep b.rep

@[simp] public theorem lift₂_mk (f: Fraction -> Fraction -> α) (hf) (a b: Fraction) : lift₂ f hf (mk a) (mk b) = f a b := by
  unfold lift₂; apply hf
  apply Fraction.reduce_spec
  apply Fraction.reduce_spec

end Rational
