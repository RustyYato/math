module

public import Math.Algebra.Semiring.Prime.Defs
public import Math.Data.Nat.Gcd
public import Math.Data.Nat.Find
public import Math.Order.Monotone

import Math.Data.Nat.Rec
import Math.Data.Nat.Factorial
import Math.Data.Finite.Algebra.Defs

open Math

namespace Nat

public inductive Classify (n: ℕ) where
| prime : IsPrime n -> Classify n
| composite : IsComposite n -> Classify n
| unit : IsUnit n -> Classify n

public theorem unit_iff_eq_one : IsUnit n ↔ n = 1 := by
  apply Iff.intro
  intro ⟨u, hu⟩
  have := u.val_mul_inv; rw [hu] at this
  exact Nat.eq_one_of_mul_eq_one_right this
  intro rfl; infer_instance

theorem minFactor_exists (n: ℕ) : ∃i: Fin (n + 3), Nat.blt 1 i && (n + 2) % i == 0 := by
  refine ⟨Fin.last _, ?_⟩
  show decide (1 < _ ∧ _ ∣ (n + 2))
  apply decide_eq_true
  apply And.intro
  apply Nat.succ_lt_succ
  apply Nat.zero_lt_succ
  apply dvd_refl

public def dvd' (a b: ℕ) := a ∣ b

instance : Decidable (dvd' a b) :=
  decidable_of_bool (b % a == 0) <| by
  unfold dvd'
  apply Iff.trans _ Nat.dvd_iff_mod_eq_zero.symm
  show decide (b % a = 0) ↔ _
  apply Iff.intro
  apply of_decide_eq_true
  apply decide_eq_true

@[expose] public def minFactor (n: ℕ) : ℕ :=
  match n with
  | 0 => 2
  | 1 => 1
  | n + 2 =>
    let k := n + 2
    Fin.find (n := k + 1) (f := fun i => Nat.blt 1 i && k % i == 0) (by exact minFactor_exists _)

theorem one_lt_minFactor (n: ℕ) : 1 < minFactor (n + 2) := by
  have := Fin.find_spec _ n.minFactor_exists
  have := of_decide_eq_true (p := (1 < (Fin.find _ n.minFactor_exists) ∧ dvd' (Fin.find _ n.minFactor_exists) (n + 2))) this
  exact this.left

theorem minFactor_dvd' (n: ℕ) : minFactor (n + 2) ∣ (n + 2) := by
  have := Fin.find_spec _ n.minFactor_exists
  have := of_decide_eq_true (p := (1 < (Fin.find _ n.minFactor_exists) ∧ dvd' (Fin.find _ n.minFactor_exists) (n + 2))) this
  exact this.right

theorem of_lt_minFactor {n: ℕ} : ∀{i}, i < minFactor (n + 2) -> 1 < i -> ¬i ∣ (n + 2) := by
  have := Fin.of_lt_find _ n.minFactor_exists
  intro i hi
  have := this ⟨i, Nat.lt_trans hi (Fin.isLt _)⟩ hi
  replace this := Bool.eq_false_iff.mp this
  replace this : 1 < i -> ¬dvd' i (n + 2) := by
    intro ha hb
    apply this
    apply Bool.and_eq_true_iff.mpr
    apply And.intro
    exact decide_eq_true ha
    have := decide_eq_true hb
    exact this
  assumption

public theorem minFactor_dvd (n: ℕ) : n.minFactor ∣ n := by
  match n with
  | 0 => apply dvd_zero
  | 1 => apply dvd_refl
  | n + 2 => apply minFactor_dvd'

public theorem minFactor_min (n: ℕ) : ∀i, i ∣ n -> 1 < i -> n.minFactor ≤ i := by
  intro i i_dvd_n hi
  match n with
  | 0 =>
    match i with
    | i + 2 => apply Nat.le_add_left
  | 1 =>
    cases Nat.dvd_one.mp i_dvd_n
    apply Nat.le_refl
  | n + 2 =>
    apply Nat.le_of_not_lt
    apply (of_lt_minFactor · _ _)
    intro hi'; assumption
    intro; assumption

theorem Int.natCast_dvd_natCast {m n : ℕ} : (m: ℤ) ∣ ↑n ↔ m ∣ n := by
  rw (occs := [2]) [←Int.natAbs_natCast m, ←Int.natAbs_natCast n]
  rw [Int.natAbs_dvd_natAbs]

theorem semiprime_iff {n: ℕ} : (∀⦃x y: ℕ⦄, n ∣ x * y -> n ∣ x ∨ n ∣ y) ∧ n ≠ 0 ↔ ∀x, x ∣ n -> x = n ∨ x = 1 := by
  apply Iff.intro
  · intro ⟨irred, nz⟩ x hx
    obtain ⟨k, rfl⟩ := hx
    rcases irred (Nat.dvd_refl _) with h | h
    · left; apply Nat.dvd_antisymm
      apply Nat.dvd_mul_right
      assumption
    · right
      have := Nat.dvd_antisymm h (Nat.dvd_mul_left _ _)
      rw (occs := [2]) [←one_mul k] at this
      exact of_mul_right₀ (by
        intro rfl
        contradiction) this
  · intro h
    apply flip And.intro
    intro rfl
    have := h 2
    contradiction
    intro a b g
    rcases h (Math.Nat.gcd n a) (Math.Nat.gcd_dvd_left _ _) with h | h
    rw [←h]
    left; apply Math.Nat.gcd_dvd_right
    right
    have := Nat.bezout n a
    rw [h, Int.natCast_one] at this
    apply Int.natCast_dvd_natCast.mp
    rw [←Int.mul_one b]
    rw [this, Int.mul_add, Int.mul_left_comm, ←Int.mul_assoc b,
      Int.mul_comm b a]
    apply Int.dvd_add
    apply Int.dvd_mul_right
    apply flip Int.dvd_trans
    apply Int.dvd_mul_right
    rw [←Int.natCast_mul]
    apply Int.natCast_dvd_natCast.mpr
    assumption

public theorem minFactor_pos (n: ℕ) : 0 < n.minFactor := by
  match n with
  | 0 | 1 => decide
  | n + 2 => exact Nat.lt_trans Nat.zero_lt_one (one_lt_minFactor _)

public theorem minFactor_prime (n: ℕ) (hn: n ≠ 1) : IsPrime n.minFactor where
  out := by
    match n with
    | 0 => nofun
    | n + 2 =>
      intro h
      have := minFactor_dvd (n + 2)
      rw [h] at this
      nomatch Nat.zero_dvd.mp this
  not_unit := by
    rw [unit_iff_eq_one]
    match n with
    | 0 => nofun
    | n + 2 =>
      intro h
      have := one_lt_minFactor n
      rw (occs := [1]) [←h] at this
      nomatch Nat.lt_irrefl _ this
  dvd_of_dvd_mul a b h := by
    apply (semiprime_iff.mpr _).left h
    intro x hx
    apply Decidable.or_iff_not_imp_right.mpr
    intro x_ne_one
    apply Nat.le_antisymm (Nat.le_of_dvd (minFactor_pos _) hx)
    apply Nat.minFactor_min
    apply Nat.dvd_trans hx
    apply minFactor_dvd
    match x with
    | 0 => nomatch (Nat.zero_dvd.mp hx ▸ minFactor_pos n)
    | x + 2 => apply Nat.succ_lt_succ; apply Nat.zero_lt_succ

public theorem gcd_eq_one_if_no_common_prime_factor (a b: ℕ) :
  (∀p, IsPrime p -> p ∣ a -> p ∣ b -> False) ↔ Math.Nat.gcd a b = 1 := by
  symm; apply Iff.intro
  · intro h p hp ha hb
    have := Math.Nat.dvd_gcd ha hb
    rw [h] at this
    have := Nat.dvd_one.mp this
    subst p
    exact one_not_prime hp
  · intro h
    induction a, b using Nat.gcd.induction with
    | H0 n =>
      rw [Math.Nat.gcd_zero_left]
      apply LEM.byContradiction
      intro hn
      exact h n.minFactor (minFactor_prime n hn)
        (Nat.dvd_zero _) (minFactor_dvd _)
    | H1 a b ha ih =>
      rw [Math.Nat.gcd_pos_left ha]
      apply ih; clear ih
      intro p hp h₀ h₁
      apply h p hp h₁
      exact (dvd_mod_iff h₁).mp h₀

public theorem prime_of_dvd_pow {p b n: ℕ} (hp: IsPrime p) : p ∣ b ^ n -> p ∣ b := by
  intro h
  induction n with
  | zero =>
    rw [pown_zero] at h
    apply Nat.dvd_trans h; apply Nat.one_dvd
  | succ n ih =>
    rw [pown_succ] at h
    rcases hp.dvd_of_dvd_mul _ _ h with h | h
    apply ih h; exact h

@[expose] public def Classify.mk (n: ℕ) : Classify n :=
  if h₁:n = 1 then
    Classify.unit (⟨1, h₁.symm⟩)
  else if h:n.minFactor = n then
    Classify.prime (by rw [←h]; exact minFactor_prime n h₁)
  else
    have := minFactor_prime n h₁
    Classify.composite {
      not_unit h := h₁ (unit_iff_eq_one.mp h)
      exists_eq_prod := by
        refine ⟨n.minFactor, n / n.minFactor, ?_, ?_, ?_⟩
        · apply IsPrime.toIsNotUnit
        · refine ⟨?_⟩; intro ⟨u, hu⟩
          have := u.inv_mul_val
          rw [hu] at this
          have := Nat.eq_one_of_mul_eq_one_left this
          have := Nat.eq_of_dvd_of_div_eq_one (minFactor_dvd _) this
          contradiction
        · rw [Nat.mul_div_cancel']
          apply minFactor_dvd
    }

@[expose] public def Classify.is_unit {n: ℕ} : Classify n -> Bool
| .unit _ => true
| _ => false
@[expose] public def Classify.is_prime {n: ℕ} : Classify n -> Bool
| .prime _ => true
| _ => false
@[expose] public def Classify.is_composite {n: ℕ} : Classify n -> Bool
| .composite _ => true
| _ => false

public instance : Subsingleton (Classify n) where
  allEq {a b} := by
    cases a <;> cases b
    any_goals rfl
    any_goals
      exfalso
      try
        apply (IsPrime.toIsNotUnit (p := n)).not_unit
      try
        apply (IsComposite.toIsNotUnit (x := n)).not_unit
      assumption
    all_goals apply False.elim (not_prime_and_composite n _ _) <;> assumption

public instance {n: ℕ} : Decidable (IsPrime n) :=
  decidable_of_bool (Classify.mk n).is_prime <| by
    apply Iff.intro
    cases Classify.mk n
    intro h
    assumption; nofun; nofun
    intro h
    rw [Subsingleton.allEq (Classify.mk n) (Classify.prime h)]; rfl
public instance {n: ℕ} : Decidable (IsComposite n) :=
  decidable_of_bool (Classify.mk n).is_composite <| by
    apply Iff.intro
    cases Classify.mk n
    nofun; intro h; assumption; nofun
    intro h
    rw [Subsingleton.allEq (Classify.mk n) (Classify.composite h)]; rfl
public instance {n: ℕ} : Decidable (IsUnit n) :=
  decidable_of_bool (n == 1) <| by
     show decide (n = 1) ↔ _
     apply decide_eq_true_iff.trans
     exact Iff.symm unit_iff_eq_one

public theorem one_lt_prime (p: ℕ) (hp: IsPrime p) : 1 < p := by
  match p with
  | 0 => nomatch zero_not_prime hp
  | 1 => nomatch one_not_prime hp
  | n + 2 =>
    apply Nat.lt_of_succ_le
    apply Nat.le_add_left

public theorem prime_gcd_eq_one_or_dvd (p x: ℕ) (hp: IsPrime p) : Math.Nat.gcd p x = 1 ∨ p ∣ x := by
  apply LEM.or_iff_not_imp_right.mpr
  intro h
  apply (gcd_eq_one_if_no_common_prime_factor _ _).mp
  rintro n hp' ⟨x, rfl⟩ ⟨y, rfl⟩
  rcases hp.dvd_of_dvd_mul n x (dvd_refl _) with h' | h'
  · apply h; apply dvd_trans h'
    exact Nat.dvd_mul_right n y
  · by_cases hx:0 < x
    have := Nat.le_of_dvd hx h'
    have h := Nat.mul_lt_mul_of_pos_left (one_lt_prime _ hp') hx
    rw [Nat.mul_one, Nat.mul_comm] at h
    exact Nat.not_lt_of_le this h
    cases Nat.not_lt.mp hx
    rw [mul_zero] at hp
    exact zero_not_prime hp

theorem exists_prime_larger (p: ℕ) : ∃i, IsPrime (p + 1 + i) := by
  suffices ∃i, p < i ∧ IsPrime i by
    obtain ⟨i, i_lt_p, prime⟩ := this
    exists i - (p + 1)
    rw [Nat.add_sub_cancel' (Nat.succ_le_of_lt i_lt_p)]
    assumption
  exists (p.fact + 1).minFactor
  have prime := minFactor_prime (p.fact + 1) (by
    intro h
    have : 1 < p.fact + 1 := by apply Nat.succ_lt_succ; exact fact_pos p
    rw [h] at this
    nomatch this)
  apply And.intro _ prime
  match p with
  | 0 => decide
  | p + 1 =>
  apply Nat.not_le.mp
  intro hp
  have min_factor_dvd_p_fact := Nat.dvd_fact _ _ ?_ hp
  have := Math.Nat.dvd_gcd_iff.mpr ⟨min_factor_dvd_p_fact, minFactor_dvd ((p + 1).fact + 1)⟩
  rw [Math.Nat.gcd_pos_left, Nat.add_mod_left,
    Nat.one_mod_eq_one.mpr, Math.Nat.gcd_comm,
    Math.Nat.gcd_one, Nat.dvd_one] at this
  exact one_not_prime (this ▸ prime)
  · intro h
    cases Nat.eq_one_of_mul_eq_one_left h
    dsimp [fact] at *
    contradiction
  · exact fact_pos (p + 1)
  · exact minFactor_pos ((p + 1).fact + 1)

def primes' (n: ℕ) : ℕ :=
  match n with
  | 0 => 2
  | n + 1 =>
    have p := primes' n
    (p + 1) + Nat.findP (P := fun i => IsPrime (p + 1 + i)) (exists_prime_larger p)

theorem primes'_strictMono : IsStrictMonotone primes' := by
  apply IsStictMonotone.of_lt_succ
  intro i
  apply Nat.lt_add_right
  apply Nat.lt_succ_self

theorem primes'_prime (i: ℕ) : IsPrime (primes' i) := by
  cases i with
  | zero => decide
  | succ i =>
  unfold primes'
  apply Nat.findP_spec (exists_prime_larger _)

theorem primes'_succ_le {n q : ℕ} (hq : IsPrime q) (h : primes' n < q) :
    primes' (n + 1) ≤ q := by
  let p := primes' n
  have hle : primes' n + 1 ≤ q := h
  have : (p + 1) + Nat.findP (exists_prime_larger p) ≤ q := by
    rw [←Nat.le_sub_iff_add_le']
    apply Nat.not_lt.mp
    intro lt_find
    have := Nat.of_lt_findP _ _ lt_find
    rw [Nat.add_sub_cancel'] at this
    contradiction
    assumption
    assumption
  simp only [primes']
  omega

theorem lt_primes' (n : ℕ) : n < primes' n := by
  induction n with
  | zero => simp [primes']
  | succ n ih => simp only [primes']; omega

theorem primes'_surj (p: ℕ) (hp: IsPrime p) : ∃i, primes' i = p := by
  have key : ∀ n, p ≤ primes' n → ∃ i, primes' i = p := by
    intro n
    induction n with
    | zero =>
      intro h
      exists 0; apply Nat.le_antisymm _ h
      show 2 ≤ p
      apply Nat.succ_le_of_lt
      apply one_lt_prime
      assumption
    | succ n ih =>
      intro h
      by_cases hn : p ≤ primes' n
      · exact ih hn
      · exact ⟨n + 1, Nat.le_antisymm (primes'_succ_le hp (Nat.lt_of_not_le hn)) h⟩
  exact key p (Nat.le_of_lt (lt_primes' p))

public def primes : Bijection ℕ { p: ℕ // IsPrime p } where
  toFun i := {
    val := primes' i
    property := primes'_prime _
  }
  injective := by
    intro a b h; dsimp at h
    exact primes'_strictMono.inj (congrArg Subtype.val h)
  surjective p := by
    have ⟨i, hi⟩ := primes'_surj p p.property; dsimp
    exists i; ext; assumption

public theorem primes_strictMono : IsStrictMonotone primes := primes'_strictMono

public def primesEquiv : ℕ ≃ { p: ℕ // IsPrime p } where
  toFun := primes
  invFun p := Nat.findP (primes.surj p)
  leftInv _ := Nat.findP_spec (primes.surj _)
  rightInv _ := by
    apply primes.inj
    apply Nat.findP_spec (primes.surj _)

public theorem primesEquiv_strictMono : IsStrictMonotone primes := primes'_strictMono

public theorem primesEquiv_toBijection_eq_primes : primesEquiv.toBijection = primes := by rfl
public theorem primesEquiv_eq_primes : (primesEquiv: ℕ -> _) = primes := by rfl
