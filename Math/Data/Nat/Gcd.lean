module

import Math.Tactic.Basic

namespace Math

public theorem Int.natCast_dvd_natCast {m n : ℕ} : (m: ℤ) ∣ ↑n ↔ m ∣ n := by
  rw (occs := [2]) [←Int.natAbs_natCast m, ←Int.natAbs_natCast n]
  rw [Int.natAbs_dvd_natAbs]

namespace Nat

structure GcdAux where
  a: ℤ
  b: ℤ
deriving Repr

private theorem xgcdAux.fueled_rec_lemma (r r': ℕ) (fuel: ℕ) (hfuel: r' < fuel + 1) (h: r' ≠ 0) :
  r % r' < fuel := by
  apply Nat.lt_of_lt_of_le
  apply Nat.mod_lt
  apply Nat.pos_of_ne_zero
  assumption
  apply Nat.le_of_lt_succ
  assumption

@[expose] public def xgcdAux.fueled (r r': ℕ) (s s' t t': ℤ) (fuel: ℕ) (hfuel: r' < fuel) : ℤ × ℤ × ℕ :=
  match fuel with
  | fuel + 1 =>
  if hr':r' = 0 then
    ⟨s, t, r⟩
  else
    let q := r / r'
    xgcdAux.fueled
      r' (r - q * r')
      s' (s - q * s')
      t' (t - q * t')
      fuel <| by
      rw [←Nat.mod_eq_sub_div_mul]
      apply xgcdAux.fueled_rec_lemma
      assumption
      assumption

theorem xgcdAux.fueled_irrel (r r': ℕ) (s s' t t': ℤ) (fuel₀ fuel₁: ℕ) (hfuel₀: r' < fuel₀) (hfuel₁: r' < fuel₁) :
  fueled r r' s s' t t' fuel₀ hfuel₀ = fueled r r' s s' t t' fuel₁ hfuel₁ := by
  induction fuel₀ using Nat.strongRecOn generalizing r r' s s' t t' fuel₁ with | _ fuel₀ ih =>
  match fuel₀, fuel₁ with
  | fuel₀ + 1, fuel₁ + 1 =>
  unfold fueled
  split; rfl
  dsimp
  apply ih
  apply Nat.lt_succ_self

@[expose] public def xgcdAux (r r': ℕ) (s s' t t': ℤ) : ℤ × ℤ × ℕ :=
  xgcdAux.fueled r r' s s' t t' (r' + 1) (Nat.lt_succ_self _)

theorem xgcdAux.fueled_eq (r r': ℕ) (s s' t t': ℤ) (fuel: ℕ) (hfuel: r' < fuel) :
  fueled r r' s s' t t' fuel hfuel = xgcdAux r r' s s' t t' := by
  apply xgcdAux.fueled_irrel

theorem xgcdAux_zero : xgcdAux r 0 s s' t t' = ⟨s, t, r⟩ := rfl
theorem xgcdAux_ne_zero (h: r' ≠ 0) : xgcdAux r r' s s' t t' =
  xgcdAux
      r' (r - r / r' * r')
      s' (s - r / r' * s')
      t' (t - r / r' * t') := by
  conv => {
    lhs; unfold xgcdAux xgcdAux.fueled
    rw [dite_eq_right h]
  }
  rw [xgcdAux.fueled_eq]
  rfl

@[expose] public def xgcd (a b: ℕ) : ℤ × ℤ × ℕ :=
  xgcdAux b a 0 1 1 0

public def gcdA (a b: ℕ) : ℤ := (xgcd a b).1
public def gcdB (a b: ℕ) : ℤ := (xgcd a b).2.1
@[expose] public def gcd (a b: ℕ) : ℕ := (xgcd a b).2.2

@[simp] theorem gcdA_zero_left : gcdA 0 b = 0 := by
  simp [gcdA, xgcd, xgcdAux_zero]
@[simp] theorem gcdB_zero_left : gcdB 0 b = 1 := by
  simp [gcdB, xgcd, xgcdAux_zero]
@[simp] theorem gcdA_zero_right (h: a ≠ 0) : gcdA a 0 = 1 := by
  simp [gcdA, xgcd, xgcdAux_ne_zero, h]; rfl
@[simp] theorem gcdB_zero_right (h: a ≠ 0) : gcdB a 0 = 0 := by
  simp [gcdB, xgcd, xgcdAux_ne_zero, h]; rfl

def GcdP (a b: ℕ) : ℤ × ℤ × ℕ -> Prop :=
  fun (s, t, r) => r = a * s + b * t

theorem GcdP_spec : GcdP a b ⟨s, t, r⟩ -> GcdP a b ⟨s', t', r'⟩ -> GcdP a b (xgcdAux r r' s s' t t') := by
  intro h₀ h₁
  induction r', r using Nat.gcd.induction generalizing s s' t t' with
  | H0 =>
    rw [xgcdAux_zero]
    assumption
  | H1 r' r r'_ne_zero ih =>
    rw [xgcdAux_ne_zero]
    rw [←Nat.mod_eq_sub_div_mul]
    apply ih
    assumption
    show _ = _
    rw [Nat.mod_eq_sub_div_mul]
    replace h₀: _ = _ := h₀
    replace h₁: _ = _ := h₁
    · rw [Int.mul_comm (r / r'), Int.mul_comm (r / r')]
      rw [Int.mul_sub, Int.mul_sub,
        Int.sub_eq_add_neg, Int.sub_eq_add_neg,
        Int.add_assoc, Int.add_left_comm _ (b * t),
        ←Int.add_assoc, ←Int.neg_add, ←Int.mul_assoc, ←Int.mul_assoc,
        ←Int.add_mul, ←h₁, ←h₀, ←Int.sub_eq_add_neg, Int.mul_comm,
        ←Nat.mod_eq_sub_div_mul]
      symm; rw [Int.sub_eq_iff_eq_add, Int.natCast_emod,
        Int.emod_add_ediv_mul]
    · apply Nat.ne_of_gt
      assumption

public theorem bezout (a b: ℕ) : gcd a b = a * gcdA a b + b * gcdB a b := by
  show ((xgcd a b).snd.snd: ℤ) = _
  apply GcdP_spec
  simp [GcdP]
  simp [GcdP]

theorem xgcdAux_eq_gcd : (xgcdAux b a s s' t t').2.2 = gcd a b := by
  induction a, b using Nat.gcd.induction generalizing s s' t t' with
  | H0 n => rw [xgcdAux_zero]; rfl
  | H1 n m npos ih =>
    rw [xgcdAux_ne_zero (Nat.ne_zero_of_lt npos)]
    unfold gcd; rw [←Nat.mod_eq_sub_div_mul, ih]
    unfold xgcd
    rw [xgcdAux_ne_zero (Nat.ne_zero_of_lt npos),
      ←Nat.mod_eq_sub_div_mul, ih]

public theorem gcd_zero_left : gcd 0 a = a := by
  rfl
public theorem gcd_pos_left (h: 0 < a) : gcd a b = gcd (b % a) a := by
  unfold gcd xgcd
  rw [xgcdAux_ne_zero, xgcdAux_eq_gcd, xgcdAux_eq_gcd,
    ←Nat.mod_eq_sub_div_mul]
  exact Nat.ne_zero_of_lt h

theorem gcd_dvd : gcd a b ∣ a ∧ gcd a b ∣ b := by
  induction a, b using Nat.gcd.induction with
  | H0 n =>
    rw [gcd_zero_left]; apply And.intro
    apply Nat.dvd_zero
    apply Nat.dvd_refl
  | H1 a b ha ih =>
    rw [gcd_pos_left ha]
    apply And.intro
    exact ih.right
    apply (Nat.dvd_mod_iff ih.right).mp
    exact ih.left

public theorem gcd_dvd_left (a b: ℕ) : gcd a b ∣ a := gcd_dvd.left
public theorem gcd_dvd_right (a b: ℕ) : gcd a b ∣ b := gcd_dvd.right

public theorem dvd_gcd_iff {a b: ℕ} : ∀{x: ℕ}, x ∣ gcd a b ↔ x ∣ a ∧ x ∣ b := by
  intro x
  induction a, b using Nat.gcd.induction with
  | H0 n =>
    rw [gcd_zero_left]
    apply Iff.intro _ And.right
    intro h; apply And.intro _ h
    apply Nat.dvd_zero
  | H1 a b ha ih =>
    rw [gcd_pos_left ha]
    apply ih.trans
    apply and_comm.trans
    apply and_congr_right
    intro x_dvd_a
    apply Nat.dvd_mod_iff x_dvd_a

public theorem dvd_gcd : x ∣ a -> x ∣ b ->  x ∣ gcd a b := by
  intro ha hb
  apply dvd_gcd_iff.mpr
  apply And.intro <;> assumption

public theorem gcd_dvd_iff {a b: ℕ} : ∀{x}, gcd a b ∣ x ↔ ∀c, c ∣ a -> c ∣ b -> c ∣ x := by
  intro x; apply Iff.intro
  · intro h c ca cb
    apply Nat.dvd_trans _ h
    apply dvd_gcd
    assumption
    assumption
  · intro h
    induction a, b using Nat.gcd.induction with
    | H0 a =>
      rw [gcd_zero_left]
      apply h
      apply Nat.dvd_zero
      apply Nat.dvd_refl
    | H1 a b a_pos ih =>
      rw [gcd_pos_left a_pos]
      apply ih; intro c c_dvd_mod c_dvd_a
      apply h; assumption
      exact (Nat.dvd_mod_iff c_dvd_a).mp c_dvd_mod

public theorem gcd_dvd' {a b: ℕ} : ∀{x}, (∀c, c ∣ a -> c ∣ b -> c ∣ x) -> gcd a b ∣ x :=
  gcd_dvd_iff.mpr

public theorem gcd_comm (a b: ℕ) : gcd a b = gcd b a := by
  apply Nat.dvd_antisymm
  all_goals
  apply dvd_gcd; apply gcd_dvd_right; apply gcd_dvd_left

public theorem gcd_assoc (a b: ℕ) : gcd (gcd a b) c = gcd a (gcd b c) := by
  apply Nat.dvd_antisymm
  iterate 2 any_goals apply dvd_gcd
  any_goals first|apply gcd_dvd_left|apply gcd_dvd_right
  any_goals
    apply Nat.dvd_trans (gcd_dvd_left _ _)
    first|apply gcd_dvd_left|apply gcd_dvd_right
  all_goals
    apply Nat.dvd_trans (gcd_dvd_right _ _)
    first|apply gcd_dvd_left|apply gcd_dvd_right

public theorem mul_gcd (k a b: ℕ) : gcd (k * a) (k * b) = k * gcd a b := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul, gcd_zero_left]
  induction a, b using Nat.gcd.induction with
  | H0 b => rw [Nat.mul_zero, gcd_zero_left, gcd_zero_left]
  | H1 a b ha ih =>
    rw [gcd_pos_left (Nat.mul_pos hk ha), gcd_pos_left ha]
    rwa [Nat.mul_mod_mul_left]

public theorem gcd_mul (a b k: ℕ) : gcd (a * k) (b * k) = gcd a b * k := by
  iterate 3 rw [Nat.mul_comm _ k]
  rw [mul_gcd]

public theorem gcd_pos_of_left (a b: ℕ) : 0 < a -> 0 < gcd a b := by
  intro ha
  apply Nat.pos_iff_ne_zero.mpr
  intro h
  have := gcd_dvd_left a b; rw [h] at this
  rw [Nat.zero_dvd.mp this] at ha
  contradiction

public theorem gcd_pos_of_right (a b: ℕ) : 0 < b -> 0 < gcd a b := by
  intro hb; rw [gcd_comm]
  apply gcd_pos_of_left; assumption

public theorem dvd_gcd_mul_iff_dvd_mul {k n m : Nat} : k ∣ gcd k n * m ↔ k ∣ n * m := by
  refine ⟨(Nat.dvd_trans · <| Nat.mul_dvd_mul_right (gcd_dvd_right _ _) m), fun ⟨y, hy⟩ ↦ ?_⟩
  rw [← gcd_mul, hy, mul_gcd]
  exact Nat.dvd_mul_right k (gcd m y)

public theorem dvd_mul_gcd_iff_dvd_mul {k n m : Nat} : k ∣ n * gcd k m ↔ k ∣ n * m := by
  rw [Nat.mul_comm, dvd_gcd_mul_iff_dvd_mul, Nat.mul_comm]

public theorem dvd_gcd_mul_gcd_iff_dvd_mul {k n m : Nat} : k ∣ gcd k n * gcd k m ↔ k ∣ n * m := by
  rw [dvd_gcd_mul_iff_dvd_mul, dvd_mul_gcd_iff_dvd_mul]

public theorem gcd_one (a: Nat) : gcd a 1 = 1 := by
  apply Nat.dvd_antisymm
  apply gcd_dvd_right
  apply Nat.one_dvd

public theorem dvd_iff_gcd_eq_left : gcd a b = a ↔ a ∣ b := by
  apply Iff.intro
  · intro h
    rw [←h]; apply gcd_dvd_right
  · intro h
    apply Nat.dvd_antisymm
    apply gcd_dvd_left
    apply dvd_gcd_iff.mpr
    apply And.intro
    apply Nat.dvd_refl
    assumption

public theorem dvd_iff_gcd_eq_right : gcd a b = b ↔ b ∣ a := by
  rw [gcd_comm]; apply dvd_iff_gcd_eq_left

public theorem gcd_mul_coprime {a b c: ℕ} (h: gcd a c = 1) : gcd a b = gcd a (b * c) := by
  apply Nat.dvd_antisymm
  apply dvd_gcd
  apply gcd_dvd_left
  apply Nat.dvd_trans
  apply gcd_dvd_right
  exact Nat.dvd_mul_right b c
  apply dvd_gcd
  exact gcd_dvd_left a (b * c)
  apply gcd_dvd'; intro k ka kb
  have kc : gcd k c = 1 := by
    rw [gcd_comm] at h
    apply flip Nat.dvd_antisymm
    apply Nat.one_dvd
    rw [Nat.gcd_comm] at h; rw [←h]
    apply dvd_gcd
    apply Nat.dvd_trans
    apply gcd_dvd_left; assumption
    apply gcd_dvd_right
  have := congrArg (fun x => x * (b: ℤ)) (bezout k c)
  rw [kc, Int.natCast_one, Int.one_mul, Int.add_mul,
    Int.mul_right_comm c, Int.mul_comm c] at this
  apply Int.natCast_dvd_natCast.mp
  rw [this]
  apply Int.dvd_add
  rw [Int.mul_assoc]; apply Int.dvd_mul_right
  apply Int.dvd_trans (Int.natCast_dvd_natCast.mpr kb)
  rw [Int.natCast_mul]
  apply Int.dvd_mul_right
