module

public import Math.Algebra.Group.Defs.Basic
public import Math.Algebra.Monoid.Order.Lemmas

import Math.Algebra.Group.Defs.Lemmas

namespace Math

public instance [LE α] [LT α] [GroupOps α] [IsOrderedCommMonoid α] [IsGroup α] : IsOrderedCancelCommMonoid α where
  le_of_mul_le_mul_left := by
    intro k a b h
    have := mul_le_mul_left h (k⁻¹)
    rwa [←mul_assoc, ←mul_assoc, inv_mul_cancel, one_mul, one_mul] at this

public instance [LE α] [LT α] [AddGroupOps α] [IsOrderedAddCommMonoid α] [IsAddGroup α] : IsOrderedCancelAddCommMonoid α where
  le_of_add_le_add_left := le_of_mul_le_mul_left (α := MulOfAdd α)

section IsOrderedCommGroup

variable [LE α] [LT α] [GroupOps α] [IsGroup α] [IsOrderedCommMonoid α]

public theorem div_le_iff_le_mul {a b c: α} : a / b ≤ c ↔ a ≤ c * b := by
  apply Iff.trans mul_le_mul_left_iff.symm
  rw [←mul_div_assoc, mul_div_cancel, mul_comm]

public theorem le_mul_iff_div_le {a b c: α} : a ≤ b * c ↔ a / c ≤ b := div_le_iff_le_mul.symm

public theorem le_div_iff_mul_le {a b c: α} : a ≤ b / c ↔ a * c ≤ b := by
  apply Iff.trans mul_le_mul_left_iff.symm
  rw [←mul_div_assoc, mul_div_cancel, mul_comm]

public theorem mul_le_iff_le_div {a b c: α} : a * b ≤ c ↔ a ≤ c / b := le_div_iff_mul_le.symm

public theorem div_lt_iff_lt_mul {a b c: α} : a / b < c ↔ a < c * b := by
  rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge,
    div_le_iff_le_mul, le_div_iff_mul_le]

public theorem lt_mul_iff_div_lt {a b c: α} : a < b * c ↔ a / c < b := div_lt_iff_lt_mul.symm

public theorem lt_div_iff_mul_lt {a b c: α} : a < b / c ↔ a * c < b := by
  rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge,
    div_le_iff_le_mul, le_div_iff_mul_le]

public theorem mul_lt_iff_lt_div {a b c: α} : a * b < c ↔ a < c / b := lt_div_iff_mul_lt.symm

public theorem inv_le_inv {a b: α} : a ≤ b -> b⁻¹ ≤ a⁻¹ := by
  intro h
  apply le_of_mul_le_mul_left
  rw [mul_inv_cancel]
  apply le_of_mul_le_mul_right
  rwa [mul_assoc, inv_mul_cancel, one_mul, mul_one]

public theorem inv_le_inv_iff {a b: α} : b⁻¹ ≤ a⁻¹ ↔ a ≤ b := by
  apply Iff.intro _ inv_le_inv
  intro h; rw [←inv_inv a, ←inv_inv b]
  exact inv_le_inv h

public theorem inv_lt_inv {a b: α} : a < b -> b⁻¹ < a⁻¹ := by
  rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge, inv_le_inv_iff, inv_le_inv_iff]
  exact id
public theorem inv_lt_inv_iff {a b: α} : b⁻¹ < a⁻¹ ↔ a < b := by
  rw [lt_iff_le_and_not_ge, lt_iff_le_and_not_ge, inv_le_inv_iff, inv_le_inv_iff]

public theorem inv_le_of_one_le {a: α} : 1 ≤ a -> a⁻¹ ≤ a := by
  intro h
  apply le_trans _ h
  rw [←one_inv]
  apply inv_le_inv
  assumption

public theorem le_inv_of_le_one {a: α} : a ≤ 1 -> a ≤ a⁻¹ := by
  intro h
  apply le_trans h
  rw [←one_inv]
  apply inv_le_inv
  assumption

public theorem inv_lt_of_one_lt {a: α} : 1 < a -> a⁻¹ < a := by
  intro h
  apply lt_trans _ h
  rw [←one_inv]
  apply inv_lt_inv
  assumption

public theorem lt_inv_of_lt_one {a: α} : a < 1 -> a < a⁻¹ := by
  intro h
  apply lt_trans h
  rw [←one_inv]
  apply inv_lt_inv
  assumption

public theorem one_le_of_inv_le [IsLinearOrder α] {a: α} : a⁻¹ ≤ a -> 1 ≤ a := by
  intro h; apply not_lt.mp
  intro g
  replace g := lt_inv_of_lt_one g
  exact lt_irrefl (lt_of_le_of_lt h g)

public theorem one_lt_of_inv_lt [IsLinearOrder α] {a: α} : a⁻¹ < a -> 1 < a := by
  intro h; apply not_le.mp
  intro g
  replace g := le_inv_of_le_one g
  exact lt_irrefl (lt_of_lt_of_le h g)

public theorem le_one_of_le_inv [IsLinearOrder α] {a: α} : a ≤ a⁻¹ -> a ≤ 1 := by
  intro h; apply not_lt.mp
  intro g
  replace g := inv_lt_of_one_lt g
  exact lt_irrefl (lt_of_le_of_lt h g)

public theorem lt_one_of_lt_inv [IsLinearOrder α] {a: α} : a < a⁻¹ -> a < 1 := by
  intro h; apply not_le.mp
  intro g
  replace g := inv_le_of_one_le g
  exact lt_irrefl (lt_of_lt_of_le h g)

public theorem div_le_div {a b c d: α} : a ≤ c -> d ≤ b -> a / b ≤ c / d := by
  intro ac db; rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul
  assumption
  apply inv_le_inv
  assumption

public theorem div_lt_div {a b c d: α} : a < c -> d < b -> a / b < c / d := by
  intro ac db; rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_lt_mul
  assumption
  apply inv_lt_inv
  assumption

end IsOrderedCommGroup

section IsOrderedAddCommGroup

variable [LE α] [LT α] [AddGroupOps α] [IsAddGroup α] [IsOrderedAddCommMonoid α]

public theorem sub_le_iff_le_add {a b c: α} : a - b ≤ c ↔ a ≤ c + b :=
  div_le_iff_le_mul (α := MulOfAdd α)

public theorem le_add_iff_sub_le {a b c: α} : a ≤ b + c ↔ a - c ≤ b := sub_le_iff_le_add.symm

public theorem le_sub_iff_add_le {a b c: α} : a ≤ b - c ↔ a + c ≤ b :=
  le_div_iff_mul_le (α := MulOfAdd α)

public theorem add_le_iff_le_sub {a b c: α} : a + b ≤ c ↔ a ≤ c - b := le_sub_iff_add_le.symm

public theorem sub_lt_iff_lt_add {a b c: α} : a - b < c ↔ a < c + b :=
  div_lt_iff_lt_mul (α := MulOfAdd α)

public theorem lt_add_iff_sub_lt {a b c: α} : a < b + c ↔ a - c < b := sub_lt_iff_lt_add.symm

public theorem lt_sub_iff_add_lt {a b c: α} : a < b - c ↔ a + c < b :=
  lt_div_iff_mul_lt (α := MulOfAdd α)

public theorem add_lt_iff_lt_sub {a b c: α} : a + b < c ↔ a < c - b := lt_sub_iff_add_lt.symm

public theorem neg_le_neg {a b: α} : a ≤ b -> -b ≤ -a :=
  inv_le_inv (α := MulOfAdd α)

public theorem neg_le_neg_iff {a b: α} : -b ≤ -a ↔ a ≤ b :=
  inv_le_inv_iff (α := MulOfAdd α)

public theorem neg_lt_neg {a b: α} : a < b -> -b < -a :=
  inv_lt_inv (α := MulOfAdd α)
public theorem neg_lt_neg_iff {a b: α} : -b < -a ↔ a < b :=
  inv_lt_inv_iff (α := MulOfAdd α)

public theorem neg_le_of_nonneg {a: α} : 0 ≤ a -> -a ≤ a :=
  inv_le_of_one_le (α := MulOfAdd α)

public theorem le_neg_of_nonpos {a: α} : a ≤ 0 -> a ≤ -a :=
  le_inv_of_le_one (α := MulOfAdd α)

public theorem neg_lt_of_pos {a: α} : 0 < a -> -a < a :=
  inv_lt_of_one_lt (α := MulOfAdd α)

public theorem lt_neg_of_neg {a: α} : a < 0 -> a < -a :=
  lt_inv_of_lt_one (α := MulOfAdd α)

public theorem nonneg_of_neg_le [IsLinearOrder α] {a: α} : -a ≤ a -> 0 ≤ a :=
  one_le_of_inv_le (α := MulOfAdd α)

public theorem pos_of_neg_lt [IsLinearOrder α] {a: α} : -a < a -> 0 < a :=
  one_lt_of_inv_lt (α := MulOfAdd α)

public theorem nonpos_of_le_neg [IsLinearOrder α] {a: α} : a ≤ -a -> a ≤ 0 :=
  le_one_of_le_inv (α := MulOfAdd α)

public theorem neg_of_lt_neg [IsLinearOrder α] {a: α} : a < -a -> a < 0 :=
  lt_one_of_lt_inv (α := MulOfAdd α)

public theorem sub_le_sub {a b c d: α} : a ≤ c -> d ≤ b -> a - b ≤ c - d :=
  div_le_div (α := MulOfAdd α)

public theorem sub_lt_sub {a b c d: α} : a < c -> d < b -> a - b < c - d :=
  div_lt_div (α := MulOfAdd α)

end IsOrderedAddCommGroup
