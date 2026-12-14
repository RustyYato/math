module

import Math.Tactic.Basic

namespace Nat

@[expose] public def fact : ℕ -> ℕ
| 0 => 1
| n + 1 => fact n * (n + 1)

public theorem fact_succ (n: ℕ) : fact (n + 1) = fact n * (n + 1) := rfl

public def fact_TR : ℕ -> ℕ := go 1
  where go (val: ℕ) : ℕ -> ℕ
  | 0 => val
  | n + 1 => go (val * (n + 1)) n

theorem mul_assoc' (a b c: ℕ) : a * b * c = a * (b * c) := by
  induction c generalizing a b with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

theorem fact_TR.go_spec : fact_TR.go val n = val * fact_TR n := by
  induction n generalizing val with
  | zero =>
    unfold fact_TR go
    rw [Nat.mul_one]
  | succ n ih =>
    unfold fact_TR go
    rw [Nat.one_mul, ih, ih, mul_assoc']

@[csimp] public theorem fact_eq_factTR : fact = fact_TR := by
  ext n; induction n with
  | zero => rfl
  | succ n ih =>
    unfold fact fact_TR fact_TR.go
    rw [fact_TR.go_spec, ih, Nat.mul_comm, Nat.one_mul]

public theorem fact_pos (n: ℕ) : 0 < n.fact := by
  induction n with
  | zero => apply Nat.zero_lt_one
  | succ n ih =>
    apply Nat.mul_pos ih
    apply Nat.zero_lt_succ

public theorem two_pow_le_fact (n: ℕ) (hn: 3 < n) : 2 ^ n ≤ n.fact := by
  cases n with
  | zero => contradiction
  | succ n =>
  cases n with
  | zero => contradiction
  | succ n =>
  cases n with
  | zero => contradiction
  | succ n =>
  cases n with
  | zero => contradiction
  | succ n =>
  clear hn
  induction n with
  | zero => decide
  | succ n ih =>
    unfold Nat.fact
    rw [Nat.pow_succ]
    apply Nat.mul_le_mul
    apply ih; apply Nat.succ_lt_succ
    apply Nat.le_add_left

public theorem fact_ne_zero (n: ℕ) : n.fact ≠ 0 := by
  intro h
  nomatch h ▸ Nat.fact_pos n

public theorem dvd_fact (n i: ℕ) (ipos: 0 < i) (hi: i ≤ n) : i ∣ n.fact := by
  cases i with
  | zero => contradiction
  | succ i =>
  cases n with
  | zero => contradiction
  | succ n =>
  clear ipos; simp at hi
  induction n with
  | zero => cases Nat.le_zero.mp hi; apply Nat.dvd_refl
  | succ n ih =>
    rcases (Nat.lt_or_eq_of_le hi) with hi | hi
    · apply Nat.dvd_trans (ih (Nat.le_of_lt_succ hi))
      apply Nat.dvd_mul_right
    · subst i
      apply Nat.dvd_mul_left

macro_rules
| `(tactic|invert_tactic_trivial) => `(tactic|apply fact_ne_zero)
