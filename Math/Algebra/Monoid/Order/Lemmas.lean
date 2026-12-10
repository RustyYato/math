module

public import Math.Algebra.Monoid.Order.Defs

import Math.Algebra.Monoid.Defs.Lemmas

namespace Math

public theorem mul_le_mul_left_iff [LE α] [LT α] [MonoidOps α] [IsOrderedCancelCommMonoid α]: ∀{k a b: α}, k * a ≤ k * b ↔ a ≤ b := ⟨le_of_mul_le_mul_left, (mul_le_mul_left · _)⟩
public theorem add_le_add_left_iff [LE α] [LT α] [AddMonoidOps α] [IsOrderedCancelAddCommMonoid α]: ∀{k a b: α}, k + a ≤ k + b ↔ a ≤ b := ⟨le_of_add_le_add_left, (add_le_add_left · _)⟩

public theorem mul_le_mul_right [LE α] [LT α] [MonoidOps α] [IsOrderedCommMonoid α]: ∀{a b : α}, a ≤ b → ∀ k, a * k ≤ b * k := by
  intro _ _ _ k
  rw [mul_comm _ k, mul_comm _ k]; apply mul_le_mul_left
  assumption
public theorem add_le_add_right [LE α] [LT α] [AddMonoidOps α] [IsOrderedAddCommMonoid α]: ∀{a b : α}, a ≤ b → ∀ k, a + k ≤ b + k := by
  intro _ _ _ k
  rw [add_comm _ k, add_comm _ k]; apply add_le_add_left
  assumption
public theorem le_of_mul_le_mul_right [LE α] [LT α] [MonoidOps α] [IsOrderedCancelCommMonoid α]: ∀{k a b: α}, a * k ≤ b * k → a ≤ b := by
  intro k _ _
  rw [mul_comm _ k, mul_comm _ k]; apply le_of_mul_le_mul_left
public theorem le_of_add_le_add_right [LE α] [LT α] [AddMonoidOps α] [IsOrderedCancelAddCommMonoid α]: ∀{k a b: α}, a + k ≤ b + k → a ≤ b := by
  intro k _ _
  rw [add_comm _ k, add_comm _ k]; apply le_of_add_le_add_left

public theorem mul_le_mul_right_iff [LE α] [LT α] [MonoidOps α] [IsOrderedCancelCommMonoid α]: ∀{k a b: α}, a * k ≤ b * k ↔ a ≤ b := ⟨le_of_mul_le_mul_right, (mul_le_mul_right · _)⟩
public theorem add_le_add_right_iff [LE α] [LT α] [AddMonoidOps α] [IsOrderedCancelAddCommMonoid α]: ∀{k a b: α}, a + k ≤ b + k ↔ a ≤ b := ⟨le_of_add_le_add_right, (add_le_add_right · _)⟩

section IsOrderedCommMonoid

variable [LE α] [LT α] [MonoidOps α] [IsOrderedCommMonoid α]

public theorem mul_le_mul {a b c d: α} : a ≤ c -> b ≤ d -> a * b ≤ c * d := by
  intro ac bd; apply le_trans
  exact mul_le_mul_left bd _
  exact mul_le_mul_right ac _

public theorem pown_le_pown {a b: α} : a ≤ b -> ∀n: ℕ, a ^ n ≤ b ^ n := by
  intro ab n
  induction n with
  | zero => rw [pown_zero, pown_zero]
  | succ n ih =>
    rw [pown_succ, pown_succ]
    apply mul_le_mul <;> assumption

public theorem mul_lt_mul_left [IsLeftCancel α] {a b: α} : a < b -> ∀k, k * a < k * b := by
  intro ab k
  apply lt_iff_le_and_not_ge.mpr
  apply And.intro
  apply mul_le_mul_left
  apply le_of_lt
  assumption
  intro g
  rw [of_mul_left (le_antisymm g (mul_le_mul_left (le_of_lt ab) _))] at ab
  exact lt_irrefl ab

public theorem mul_lt_mul_right [IsLeftCancel α] {a b: α} : a < b -> ∀k, a * k < b * k := by
  intro ab k; rw [mul_comm _ k ,mul_comm _ k]
  apply mul_lt_mul_left
  assumption

public theorem mul_lt_mul [IsLeftCancel α] {a b c d: α} : a < c -> b < d -> a * b < c * d := by
  intro ac bd; apply lt_trans
  exact mul_lt_mul_left bd _
  exact mul_lt_mul_right ac _
public theorem mul_lt_mul_of_lt_of_le [IsLeftCancel α] {a b c d: α} : a < c -> b ≤ d -> a * b < c * d := by
  intro ac bd; apply lt_of_le_of_lt
  exact mul_le_mul_left bd _
  exact mul_lt_mul_right ac _
public theorem mul_lt_mul_of_le_of_lt [IsLeftCancel α] {a b c d: α} : a ≤ c -> b < d -> a * b < c * d := by
  intro ac bd; apply lt_of_lt_of_le
  exact mul_lt_mul_left bd _
  exact mul_le_mul_right ac _

public theorem le_mul_left {a b: α} (h: 1 ≤ b) : a ≤ b * a := by
  rw (occs := [1]) [←one_mul a]
  apply mul_le_mul_right
  assumption

public theorem le_mul_right {a b: α} (h: 1 ≤ b) : a ≤ a * b := by
  rw [mul_comm _ b]; apply le_mul_left; assumption

public theorem one_le_mul {a b: α} (ha: 1 ≤ a) (hb: 1 ≤ b) : 1 ≤ a * b := by
  rw [←mul_one 1]
  apply mul_le_mul
  assumption
  assumption

public theorem one_le_pown (n: ℕ) {a: α} (ha: 1 ≤ a) : 1 ≤ a ^ n := by
  induction n with
  | zero => rw [pown_zero]
  | succ n ih => rw [pown_succ]; apply one_le_mul <;> assumption

public theorem one_lt_mul [IsLeftCancel α] {a b: α} (ha: 1 < a) (hb: 1 < b) : 1 < a * b := by
  rw [←mul_one 1]
  apply mul_lt_mul
  assumption
  assumption

public theorem pown_strict_mono (n: ℕ) (h: 0 < n) [IsLeftCancel α] : IsStrictMonotone (α := α) (· ^ n) := by
  intro a b h; dsimp
  cases n with
  | zero => contradiction
  | succ n =>
  induction n with
  | zero => simpa [pown_one]
  | succ n ih =>
    rw [pown_succ a, pown_succ b]
    apply mul_lt_mul
    apply ih
    apply Nat.zero_lt_succ
    assumption

end IsOrderedCommMonoid

section IsOrderedAddCommMonoid

variable [LE α] [LT α] [AddMonoidOps α] [IsOrderedAddCommMonoid α]

public theorem add_le_add {a b c d: α} : a ≤ c -> b ≤ d -> a + b ≤ c + d :=
  mul_le_mul (α := MulOfAdd α)

public theorem nsmul_le_nsmul {a b: α} : a ≤ b -> ∀n: ℕ, n • a ≤ n • b :=
  pown_le_pown (α := MulOfAdd α)

public theorem add_lt_add_left [IsLeftAddCancel α] {a b: α} : a < b -> ∀k, k + a < k + b :=
  mul_lt_mul_left (α := MulOfAdd α)

public theorem add_lt_add_right [IsLeftAddCancel α] {a b: α} : a < b -> ∀k, a + k < b + k :=
  mul_lt_mul_right (α := MulOfAdd α)

public theorem add_lt_add [IsLeftAddCancel α] {a b c d: α} : a < c -> b < d -> a + b < c + d :=
  mul_lt_mul (α := MulOfAdd α)
public theorem add_lt_add_of_lt_of_le [IsLeftAddCancel α] {a b c d: α} : a < c -> b ≤ d -> a + b < c + d :=
  mul_lt_mul_of_lt_of_le (α := MulOfAdd α)
public theorem add_lt_add_of_le_of_lt [IsLeftAddCancel α] {a b c d: α} : a ≤ c -> b < d -> a + b < c + d :=
  mul_lt_mul_of_le_of_lt (α := MulOfAdd α)

public theorem le_add_left {a b: α} (h: 0 ≤ b) : a ≤ b + a :=
  le_mul_left (α := MulOfAdd α) h

public theorem le_add_right {a b: α} (h: 0 ≤ b) : a ≤ a + b :=
  le_mul_right (α := MulOfAdd α) h

public theorem nonneg_add {a b: α} (ha: 0 ≤ a) (hb: 0 ≤ b) : 0 ≤ a + b :=
  one_le_mul (α := MulOfAdd α) ha hb

public theorem nonneg_nsmul (n: ℕ) {a: α} (ha: 0 ≤ a) : 0 ≤ n • a :=
  one_le_pown (α := MulOfAdd α) n ha

public theorem pos_add [IsLeftAddCancel α] {a b: α} (ha: 0 < a) (hb: 0 < b) : 0 < a + b :=
  one_lt_mul (α := MulOfAdd α) ha hb

public theorem nsmul_strict_mono (n: ℕ) (h: 0 < n) [IsLeftAddCancel α] : IsStrictMonotone (α := α) (n • ·) :=
  pown_strict_mono (α := MulOfAdd α) n h

end IsOrderedAddCommMonoid

section IsOrderedCommMonoid

variable [LE α] [LT α] [MonoidOps α] [IsLeftCancel α] [IsOrderedCommMonoid α] [IsLinearOrder α]

public theorem le_of_pown_le_pown (a b: α) (n: ℕ) (h: 0 < n) : a ^ n ≤ b ^ n -> a ≤ b :=
  (pown_strict_mono n h).le_iff_le.mp

end IsOrderedCommMonoid

section IsOrderedAddCommMonoid

variable [LE α] [LT α] [AddMonoidOps α] [IsLeftAddCancel α] [IsOrderedAddCommMonoid α] [IsLinearOrder α]

public theorem le_of_nsmul_le_nsmul (a b: α) (n: ℕ) (h: 0 < n) : n • a ≤ n •  b -> a ≤ b :=
  (nsmul_strict_mono n h).le_iff_le.mp

end IsOrderedAddCommMonoid

section IsOrderedCancelCommMonoid

variable [LE α] [LT α] [MonoidOps α] [IsOrderedCancelCommMonoid α]

public theorem lt_of_mul_lt_mul_left : ∀{k a b: α}, k * a < k * b → a < b := by
  intro k a b h; rw [lt_iff_le_and_not_ge] at *
  obtain ⟨h, g⟩ := h; apply And.intro
  apply le_of_mul_le_mul_left
  assumption
  intro g'; apply g
  apply mul_le_mul_left
  assumption

public theorem lt_of_mul_lt_mul_right : ∀{k a b: α}, a * k < b * k → a < b := by
  intro k a b h; rw [mul_comm _ k, mul_comm _ k] at h
  apply lt_of_mul_lt_mul_left
  assumption

end IsOrderedCancelCommMonoid

section IsOrderedCancelAddCommMonoid

variable [LE α] [LT α] [AddMonoidOps α] [IsOrderedCancelAddCommMonoid α]

public theorem lt_of_add_lt_add_left : ∀{k a b: α}, k + a < k + b → a < b :=
  lt_of_mul_lt_mul_left (α := MulOfAdd α)

public theorem lt_of_add_lt_add_right : ∀{k a b: α}, a + k < b + k → a < b :=
  lt_of_mul_lt_mul_right (α := MulOfAdd α)

end IsOrderedCancelAddCommMonoid
