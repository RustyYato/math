module

public import Math.Algebra.Field.Defs.Basic
public import Math.Data.Nat.Gcd

import Math.Data.Nat.Prime
public import Math.Algebra.Ring.Defs.Lemmas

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
deriving DecidableEq

public structure Rational extends rep: Fraction where
  ofFract :: reduced: Math.Nat.gcd num.natAbs den = 1
-- deriving DecidableEq

notation "ℚ" => Rational

attribute [-instance] Std.LawfulBEqOrd.lawfulBEq
  Std.instLawfulBEqOfLawfulOrderBEqOfIsPartialOrder
  Int.instLinearOrderPackage

public instance  : DecidableEq ℚ :=
  fun a b => decidable_of_bool (
    a.num == b.num && a.den == b.den
  ) <| by
  simp only [Bool.and_eq_true, beq_iff_eq]
  obtain ⟨⟨_, _⟩, _⟩ := a
  obtain ⟨⟨_, _⟩, _⟩ := b
  dsimp at *
  apply Iff.intro
  intro ⟨_, _⟩; congr
  intro h; cases h; trivial

public instance : Repr ℚ where
  reprPrec q := reprPrec ((Float.ofInt q.num) / (Float.ofNat q.den))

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

@[expose] public def reduce (q: Fraction) : Fraction :=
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

public instance : IntCast Fraction where
  intCast n := {
    num := n
    den := 1
    den_pos := Nat.zero_lt_one
  }

public instance : NatCast Fraction where
  natCast n := (n: ℤ)

public instance : Zero Fraction where
  zero := (0: ℤ)

public instance : One Fraction where
  one := (1: ℤ)

public instance : Add Fraction where
  add a b := {
    num := a.num * b.den + b.num * a.den
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos
  }

public instance : Sub Fraction where
  sub a b := {
    num := a.num * b.den - b.num * a.den
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos
  }

public instance : Neg Fraction where
  neg a := {
    num := -a.num
    den := a.den
    den_pos := a.den_pos
  }

public instance : Mul Fraction where
  mul a b := {
    num := a.num * b.num
    den := a.den * b.den
    den_pos := Nat.mul_pos a.den_pos b.den_pos
  }

public instance : Pow Fraction ℕ where
  pow a n := {
    num := a.num ^ n
    den := a.den ^ n
    den_pos := Nat.pow_pos a.den_pos
  }

public instance : CheckedInv Fraction fun p => ¬p ≈ 0 where
  checked_inv a ha := {
    num := a.den * a.num.sign
    den := a.num.natAbs
    den_pos := Int.natAbs_pos.mpr <| by
      intro h; apply ha
      show _ = 0 * _
      simp [h]
  }

@[simp] public theorem intCast_num (n: ℤ) : (n: Fraction).num = n := rfl
@[simp] public theorem intCast_den (n: ℤ) : (n: Fraction).den = 1 := rfl
@[simp] public theorem natCast_num (n: ℕ) : (n: Fraction).num = n := rfl
@[simp] public theorem natCast_den (n: ℕ) : (n: Fraction).den = 1 := rfl
@[simp] public theorem zero_num : (0: Fraction).num = 0 := rfl
@[simp] public theorem zero_den : (0: Fraction).den = 1 := rfl
@[simp] public theorem one_num : (1: Fraction).num = 1 := rfl
@[simp] public theorem one_den : (1: Fraction).den = 1 := rfl
@[simp] public theorem add_num (a b: Fraction) : (a + b).num = a.num * b.den + b.num * a.den := rfl
@[simp] public theorem add_den (a b: Fraction) : (a + b).den = a.den * b.den := rfl
@[simp] public theorem sub_num (a b: Fraction) : (a - b).num = a.num * b.den - b.num * a.den := rfl
@[simp] public theorem sub_den (a b: Fraction) : (a - b).den = a.den * b.den := rfl
@[simp] public theorem mul_num (a b: Fraction) : (a * b).num = a.num * b.num := rfl
@[simp] public theorem mul_den (a b: Fraction) : (a * b).den = a.den * b.den := rfl
@[simp] public theorem inv_num (a: Fraction) (ha: ¬a ≈ 0) : (a⁻¹?).num = a.den * a.num.sign := rfl
@[simp] public theorem inv_den (a: Fraction) (ha: ¬a ≈ 0) : (a⁻¹?).den = a.num.natAbs := rfl
@[simp] public theorem pown_num (a: Fraction) (n: ℕ) : (a ^ n).num = a.num ^ n := rfl
@[simp] public theorem pown_den (a: Fraction) (n: ℕ) : (a ^ n).den = a.den ^ n := rfl
@[simp] public theorem neg_num (a: Fraction) : (-a).num = -a.num := rfl
@[simp] public theorem neg_den (a: Fraction) : (-a).den = a.den := rfl

public instance : IsLawfulPowN Fraction where
  pown_zero a := by ext <;> simp
  pown_succ a n := by ext <;> simp [pown_succ]

public instance : IsLawfulSub Fraction where
  sub_eq_add_neg a b := by
    ext <;> dsimp
    rw [sub_eq_add_neg, neg_mul_left]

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

public theorem exact {a b: Fraction} (h: mk a = mk b) : a ≈ b := by
  apply Fraction.trans (Fraction.symm a.reduce_spec)
  apply Fraction.trans _ b.reduce_spec
  show (mk a).rep ≈ (mk b).rep
  rw [h]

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

@[expose] public def lift (f: Fraction -> α) (_hf: ∀a b, a ≈ b -> f a = f b) (q: ℚ) : α :=
  f q.rep

@[simp] public theorem lift_mk (f: Fraction -> α) (hf) (q: Fraction) : lift f hf (mk q) = f q := by
  unfold lift; apply hf;
  apply Fraction.reduce_spec

@[expose] public def lift₂ (f: Fraction -> Fraction -> α) (_hf: ∀a b c d, a ≈ c -> b ≈ d -> f a b = f c d) (a b: ℚ) : α :=
  f a.rep b.rep

@[simp] public theorem lift₂_mk (f: Fraction -> Fraction -> α) (hf) (a b: Fraction) : lift₂ f hf (mk a) (mk b) = f a b := by
  unfold lift₂; apply hf
  apply Fraction.reduce_spec
  apply Fraction.reduce_spec

public theorem rep_inj : Function.Injective Rational.rep := by
  intro a b _; cases a; cases b; congr

@[simp] public theorem mk_rep (q: ℚ) : mk q.rep = q := by
  apply rep_inj; apply Fraction.is_reduced_spec
  apply Fraction.reduce_is_reduced
  apply Rational.reduced
  apply Fraction.reduce_spec

public instance : IntCast ℚ where
  intCast n := {
    rep := n
    reduced := by dsimp; rw [Nat.gcd_one]
  }

public instance : NatCast ℚ where
  natCast n := (n: ℤ)
public instance : Zero ℚ where
  zero := (0: ℤ)
public instance : One ℚ where
  one := (1: ℤ)

public theorem mk_intCast (n: ℤ) : n = mk n := by
  apply rep_inj
  symm; apply Fraction.is_reduced_spec
  apply Fraction.reduce_is_reduced
  apply Rational.reduced
  apply Fraction.reduce_spec

public theorem mk_natCast (n: ℕ) : n = mk n := mk_intCast _
public theorem mk_zero : 0 = mk 0 := mk_intCast _
public theorem mk_one : 1 = mk 1 := mk_intCast _

public instance : Add ℚ where
  add := lift₂ (fun a b => mk (a + b)) <| by
    intro a b c d ac bd; apply sound
    show _ = _; dsimp
    rw [add_mul, add_mul,
    mul_comm_mul, ac,
    mul_comm (c.den: ℤ) (d.den: ℤ), mul_comm_mul b.num, bd,
    mul_comm_mul, mul_comm (a.den: ℤ), mul_comm_mul, mul_comm (b.den: ℤ)]
    congr 1
    rw [mul_comm (a.den: ℤ), mul_comm_mul, mul_comm (b.den: ℤ)]

@[simp] public theorem mk_add (a b: Fraction) : mk a + mk b = mk (a + b) := lift₂_mk _ _ _ _

public instance : Mul ℚ where
  mul := lift₂ (fun a b => mk (a * b)) <| by
    intro a b c d ac bd; apply sound
    show _ = _; dsimp
    rw [mul_comm_mul, mul_comm_mul c.num, ac, bd]

@[simp] public theorem mk_mul (a b: Fraction) : mk a * mk b = mk (a * b) := lift₂_mk _ _ _ _

public instance : SMul ℤ ℚ where
  smul a b := a * b
public instance : SMul ℕ ℚ where
  smul a b := a * b

@[local simp] public theorem zsmul_eq_intCast_mul (a: ℤ) (b: ℚ) : a • b = a * b := rfl
@[local simp] public theorem nsmul_eq_natCast_mul (a: ℕ) (b: ℚ) : a • b = a * b := rfl

public instance : Pow ℚ ℕ where
  pow a n := {
    rep := a.rep ^ n
    reduced := by
      apply (Nat.gcd_eq_one_if_no_common_prime_factor _ _).mp
      intro p hp ha hb
      dsimp at ha hb
      rw [Int.natAbs_pow] at ha
      replace ha := Nat.prime_of_dvd_pow hp ha
      replace hb := Nat.prime_of_dvd_pow hp hb
      have := Nat.dvd_gcd ha hb
      rw [a.reduced] at this
      cases Nat.dvd_one.mp this
      exact one_not_prime hp
  }

theorem congr_pown (a b: Fraction) (h: a ≈ b) (n: ℕ): a ^ n ≈ b ^ n := by
  induction n with
  | zero => rw [pown_zero, pown_zero]
  | succ n ih =>
    rw [pown_succ, pown_succ]
    apply exact; rw [←mk_mul, ←mk_mul, sound ih, sound h]

@[simp] public theorem mk_pown (a: Fraction) (n: ℕ) : (mk a) ^ n = mk (a ^ n) := by
  apply rep_inj
  apply Fraction.is_reduced_spec
  apply Rational.reduced
  apply Fraction.reduce_is_reduced
  apply Fraction.trans _ (Fraction.symm (Fraction.reduce_spec _))
  apply congr_pown
  apply Fraction.reduce_spec

public instance : Neg ℚ where
  neg a := {
    num := -a.num
    den := a.den
    den_pos := a.den_pos
    reduced := by rw [Int.natAbs_neg, a.reduced]
  }

theorem congr_neg (a b: Fraction) (h: a ≈ b): -a ≈ -b := by
  show _ = _; dsimp
  rw [←neg_mul_left, ←neg_mul_left, h]

@[simp] public theorem mk_neg (a: Fraction) : -mk a = mk (-a) := by
  apply rep_inj
  apply Fraction.is_reduced_spec
  apply Rational.reduced
  apply Fraction.reduce_is_reduced
  apply Fraction.trans _ (Fraction.symm (Fraction.reduce_spec _))
  apply congr_neg
  apply Fraction.reduce_spec

public instance : Sub ℚ where
  sub := lift₂ (fun a b => mk (a - b)) <| by
    intro a b c d ac bd; apply sound
    rw [sub_eq_add_neg, sub_eq_add_neg]
    apply exact; rw [←mk_add, ←mk_add, ←mk_neg, ←mk_neg,
      sound ac, sound bd]

@[simp] public theorem mk_sub (a b: Fraction) : mk a - mk b = mk (a - b) := lift₂_mk _ _ _ _

public instance : IsComm ℚ where
  mul_comm a b := by
    induction a with | _ a =>
    induction b with | _ b =>
    simp; apply sound
    show _ = _; simp
    ac_rfl
public instance : IsLeftDistrib ℚ where
  mul_add a b c := by
    induction a with | _ a =>
    induction b with | _ b =>
    induction c with | _ c =>
    simp; apply sound
    show _ = _; simp [add_mul, mul_add]
    ac_rfl
public instance : IsRing ℚ where
  add_assoc a b c := by
    induction a with | _ a =>
    induction b with | _ b =>
    induction c with | _ c =>
    simp; apply sound
    show _ = _; simp [add_mul]
    ac_rfl
  add_zero a := by
    induction a with | _ a =>
    simp [mk_zero]; apply sound
    show _ = _; simp
  zero_add a := by
    induction a with | _ a =>
    simp [mk_zero]; apply sound
    show _ = _; simp
  mul_assoc a b c := by
    induction a with | _ a =>
    induction b with | _ b =>
    induction c with | _ c =>
    simp; apply sound
    show _ = _; simp
    ac_rfl
  one_mul a := by
    induction a with | _ a =>
    simp [mk_one]; apply sound
    show _ = _; simp
  mul_one a := by
    induction a with | _ a =>
    simp [mk_one]; apply sound
    show _ = _; simp
  zero_mul a := by
    induction a with | _ a =>
    simp [mk_zero]; apply sound
    show _ = _; simp
  mul_zero a := by
    induction a with | _ a =>
    simp [mk_zero]; apply sound
    show _ = _; simp
  zero_nsmul a := by
    induction a with | _ a =>
    simp [mk_natCast, mk_zero]; apply sound
    show _ = _; simp
  succ_nsmul a n := by
    induction a with | _ a =>
    simp [mk_natCast]; apply sound
    show _ = _; simp [add_mul]
    ac_rfl
  sub_eq_add_neg a b := by
    induction a with | _ a =>
    induction b with | _ b =>
    simp [sub_eq_add_neg]
  ofNat_zsmul a n := by
    induction a with | _ a =>
    simp [mk_intCast, mk_natCast]
    apply sound; show _ = _; simp
  negSucc_zsmul a n := by
    induction a with | _ a =>
    simp [mk_intCast, mk_natCast]
    apply sound; show _ = _; simp [Int.negSucc_eq]
    rw [←neg_mul_left]
  intCast_ofNat n := by
    simp [mk_natCast, mk_intCast]
    apply sound; show _ = _; simp
  intCast_negSucc n := by
    simp [mk_natCast, mk_intCast]
    apply sound; show _ = _; simp [Int.negSucc_eq]
  neg_add_cancel a := by
    induction a with | _ a =>
    simp [mk_zero]; apply sound
    show _ = _; simp
    rw [←neg_mul_left, neg_add_cancel]
  add_comm a b := by
    induction a with | _ a =>
    induction b with | _ b =>
    simp; apply sound
    show _ = _; simp
    ac_rfl
  natCast_zero := rfl
  natCast_succ n := by
    simp [mk_natCast, mk_one]
    apply sound; show _ = _
    simp
  pown_zero a := by
    induction a with | mk a =>
    simp [pown_zero, mk_one]
  pown_succ a n := by
    induction a with | mk a =>
    simp [pown_succ]

public instance : CheckedInv? ℚ where
  checked_inv a ha := {
    rep := a.rep⁻¹?~(by
      intro h; apply ha
      rw [←mk_rep a, mk_zero]
      apply sound
      assumption)
    reduced := by
      simp
      rw [Int.natAbs_mul, Int.natAbs_sign, Int.natAbs_natCast,
        Nat.gcd_comm, ite_eq_right, mul_one, a.reduced]
      intro h; apply ha
      rw [mk_zero, ←mk_rep a]
      apply sound
      show _ = _
      simp [h]
  }

theorem congr_inv? (a b: Fraction) (ha: ¬a ≈ 0) (hb: ¬b ≈ 0) (h: a ≈ b) : a⁻¹? ≈ b⁻¹? := by
  show _ = _; simp
  rw [mul_right_comm,
    ←Int.natAbs_natCast a.den,
    ←Int.natCast_mul, ←Int.natAbs_mul,
    mul_comm (a.den: ℤ), ←h,
    Int.natAbs_mul, Int.natCast_mul,
    mul_comm, ←mul_assoc, Int.sign_mul_natAbs,
    Int.natAbs_natCast]
  rw [mul_right_comm (b.den: ℤ),
    ←Int.natAbs_natCast b.den,
    ←Int.natCast_mul, ←Int.natAbs_mul,
    mul_comm (b.den: ℤ), h,
    Int.natAbs_mul, Int.natCast_mul,
    mul_comm (_ * _), ←mul_assoc, Int.sign_mul_natAbs,
    Int.natAbs_natCast, Int.natAbs_natCast, h]

@[simp] public theorem mk_inv? (a: Fraction) (ha: mk a ≠ 0) : (mk a)⁻¹? = mk (a⁻¹?~(by
  intro h; apply ha
  rw [mk_zero]; apply sound
  assumption)) := by
  apply rep_inj
  apply Fraction.is_reduced_spec
  apply Rational.reduced
  apply Fraction.reduce_is_reduced
  apply Fraction.trans _ (Fraction.symm (Fraction.reduce_spec _))
  apply congr_inv?
  apply Fraction.reduce_spec

public instance : FieldOps ℚ where
  checked_div a b h := a * b⁻¹?
  checked_pow a n h :=
    match n with
    | (n: ℕ) => a ^ n
    | Int.negSucc n => a⁻¹? ^ (n + 1)

public instance : IsZeroNeOne ℚ where
  zero_ne_one := by decide
public instance : IsGroupWithZero ℚ where
  div?_eq_mul_inv? _ _ _ := rfl
  powz?_ofNat _ _ := rfl
  powz?_negSucc _ _ _ := rfl
  inv?_mul_cancel a h := by
    induction a with | _ a =>
    simp [mk_one]; apply sound
    show _ = _; simp
    rw [mul_assoc, Int.sign_mul_self, mul_comm]

public instance : IsField ℚ where

public instance : NeZero ((2: ℕ): ℚ) where
  out := by decide

public instance : OfScientific ℚ where
  ofScientific n b m :=
      (n * ((10: ℕ): ℚ) ^? (bif b then -m else m): ℚ)

end Rational
