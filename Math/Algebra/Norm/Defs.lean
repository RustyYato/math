module

import Math.Tactic.Basic
import Math.Tactic.Invert

namespace Math

public class Norm (α: Type*) (κ: outParam Type*) where
  norm: α -> κ

notation "‖" a "‖" => Norm.norm a

public class IsLawfulSemiNorm (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [Add α] [Zero κ] [Add κ] [Mul κ] [LE κ] : Prop where
  nonneg_norm (a: α) : 0 ≤ ‖a‖
  smul_norm (k: κ) (a: α) : ‖k • a‖ = ‖k‖ * ‖a‖
  norm_add_le_add_norm (a b: α) : ‖a + b‖ ≤ ‖a‖ + ‖b‖

public class IsLawfulNorm (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [Zero α] [Add α] [Zero κ] [Add κ] [Mul κ] [LE κ]
  : Prop extends IsLawfulSemiNorm α κ where
  norm_eq_zero_iff {a: α} : ‖a‖ = 0 ↔ a = 0

public class IsLawfulSubMulNorm (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [Add α] [Mul α] [Zero κ] [Add κ] [Mul κ] [LE κ]
  : Prop extends IsLawfulSemiNorm α κ where
  norm_mul_le_mul_norm (a b: α) : ‖a * b‖ ≤ ‖a‖ * ‖b‖

public class IsLawfulSubInvNorm (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [One α] [Add α] [Mul α] [Zero κ] [Add κ] [Mul κ] [LE κ] [LT κ]
  : Prop extends IsLawfulSubMulNorm α κ where
  norm_inv_le_const : ∃k: κ, 0 < k ∧ ∀a b: α, a * b = 1 -> ‖a‖ * ‖b‖ ≤ k

export IsLawfulSubInvNorm (norm_inv_le_const)

public class IsLawfulMulNorm (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [Add α] [Mul α] [Zero κ] [Add κ] [Mul κ] [LE κ]
  : Prop extends IsLawfulSemiNorm α κ where
  norm_mul (a b: α) : ‖a * b‖ = ‖a‖ * ‖b‖

public abbrev IsLawfulSemiAbsoluteValue (α: Type*)
  [Norm α α] [Zero α] [Add α] [Mul α] [LE α] := IsLawfulSemiNorm α α
public abbrev IsLawfulAbsoluteValue (α: Type*)
  [Norm α α] [Zero α] [Add α] [Mul α] [LE α] := IsLawfulNorm α α

public class IsLawfulNormOne (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [One α] [Add α] [Zero κ] [One κ] [Add κ] [Mul κ] [LE κ] : Prop where
  norm_one : ‖(1: α)‖ = 1
public class IsLawfulNormNatCast (α: Type*) (κ: outParam Type*)
  [Norm α κ] [Norm κ κ] [SMul κ α] [NatCast α] [Add α] [Zero κ] [NatCast κ] [Add κ] [Mul κ] [LE κ] : Prop where
  norm_natCast (n: ℕ) : ‖(n: α)‖ = n

public class IsLawfulRealAbsoluteValue (α: Type*)
  [Norm α α] [Zero α] [Add α] [Mul α] [LE α]
  : Prop extends IsLawfulAbsoluteValue α where
  norm_of_nonneg (a: α) (h: 0 ≤ a) : ‖a‖ = a
  le_abs (a: α) : a ≤ ‖a‖

public class IsLawfulNormNeg (α: Type*) (κ: outParam Type*) [Norm α κ] [Neg α] : Prop  where
  norm_neg (a: α) : ‖-a‖ = ‖a‖
public class IsLawfulNormLe (α: Type*) [Norm α α] [Neg α] [LE α] : Prop  where
  norm_le {a x: α} : -a ≤ x -> a ≤ x -> ‖a‖ ≤ x

export IsLawfulSemiNorm (
  nonneg_norm
  smul_norm
  norm_add_le_add_norm
)
export IsLawfulNorm (norm_eq_zero_iff)
export IsLawfulRealAbsoluteValue (norm_of_nonneg le_abs)
export IsLawfulSubMulNorm (norm_mul_le_mul_norm)
export IsLawfulMulNorm (norm_mul)
export IsLawfulNormNeg (norm_neg)
export IsLawfulNormLe (norm_le)
export IsLawfulNormOne (norm_one)
export IsLawfulNormNatCast (norm_natCast)

public theorem of_norm_eq_zero
  [Norm α κ] [Norm κ κ] [SMul κ α] [Zero α] [Add α] [Zero κ] [Add κ] [Mul κ] [LE κ]
  [IsLawfulNorm α κ] {a: α} : ‖a‖ = 0 -> a = 0 := norm_eq_zero_iff.mp

public theorem norm_zero
  [Norm α κ] [Norm κ κ] [SMul κ α] [Zero α] [Add α] [Zero κ] [Add κ] [Mul κ] [LE κ]
  [IsLawfulNorm α κ] : ‖(0: α)‖ = 0 := norm_eq_zero_iff.mpr rfl

public instance
  [Norm α α] [Zero α] [Add α] [Mul α] [LE α]
  [IsLawfulAbsoluteValue α] :
  IsLawfulMulNorm α α where
  norm_mul := smul_norm

public instance : Norm ℕ ℕ where
  norm := id
public instance : Norm ℤ ℤ where
  norm a := a.natAbs

public instance : IsLawfulRealAbsoluteValue ℕ where
  nonneg_norm := Nat.zero_le
  smul_norm _ _ := rfl
  norm_add_le_add_norm _ _ := Nat.le_refl _
  norm_eq_zero_iff := Iff.rfl
  norm_of_nonneg _ _ := rfl
  le_abs := Nat.le_refl
public instance : IsLawfulSubMulNorm ℕ ℕ where
  norm_mul_le_mul_norm _ _ := Nat.le_refl _

public instance : IsLawfulRealAbsoluteValue ℤ where
  nonneg_norm _ := Int.natCast_nonneg _
  smul_norm k a := by
    show (Int.natAbs (k * a): ℤ) = Int.natAbs k * Int.natAbs a
    rw [Int.natAbs_mul, Int.natCast_mul]
  norm_of_nonneg _ := Int.natAbs_of_nonneg
  le_abs _ := Int.le_natAbs
  norm_eq_zero_iff := Int.ofNat_inj.trans Int.natAbs_eq_zero
  norm_add_le_add_norm a b := by
    show (Int.natAbs (a + b): ℤ) ≤ Int.natAbs a + Int.natAbs b
    apply Int.ofNat_le.mpr
    exact Int.natAbs_add_le a b
public instance : IsLawfulSubMulNorm ℤ ℤ where
  norm_mul_le_mul_norm a b := by rw [norm_mul]; apply Int.le_refl

public theorem norm_ne_zero_of_ne_zero
  [Norm α κ] [Norm κ κ] [SMul κ α] [Zero α] [Add α] [Zero κ] [Add κ] [Mul κ] [LE κ]
  [IsLawfulNorm α κ] {a: α} (h: a ≠ 0) : ‖a‖ ≠ 0 := by
  intro g; apply h
  apply of_norm_eq_zero; assumption

macro_rules
| `(tactic|invert_tactic_trivial) => `(tactic|first|apply norm_ne_zero_of_ne_zero <;> invert_tactic)
