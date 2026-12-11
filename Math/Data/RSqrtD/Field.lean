module

public import Math.Data.RSqrtD.Ring
public import Math.Algebra.Field.Defs.Basic

import Math.Algebra.Field.Defs.Lemmas
import Math.Algebra.Group.Action.Defs.Basic

namespace Math.RsqrtD

public class NoSolution (α: Type*) {R: Type*}
  [SemiringOps α] [SemiringOps R] [AlgebraMap R α]
  (r: R) where
  sq_ne_r (a: α) : a ^ 2 ≠ algebraMap R r

variable
  [FieldOps α] [IsField α]
  [SemiringOps R] [IsSemiring R]
  [SMul R α] [AlgebraMap R α] [IsAlgebra R α]
  {r: R}

@[expose] public def magnitude_sq (a: RsqrtD α r) : α :=
  a.real ^ 2 - r • (a.imag ^ 2)

theorem magnitude_sq_eq_mul_conj (a: RsqrtD α r) : ofReal a.magnitude_sq = a * a.conj := by
  ext <;> dsimp
  rw [←neg_mul_right, ←smul_mul, ←sub_eq_add_neg, ←pown_two, ←pown_two]; rfl
  rw [←neg_mul_right, mul_comm, neg_add_cancel]

theorem mul_conj_imag (a: RsqrtD α r) : (a * conj a).imag = 0 := by
  dsimp; rw [mul_comm, ←add_mul, neg_add_cancel, zero_mul]

variable [NoSolution α r] [ExcludedMiddleEq α]

instance : ExcludedMiddleEq (RsqrtD α r) := by
  intro ⟨a, b⟩ ⟨c, d⟩; refine ⟨?_⟩
  rcases em (a = c) with h | h
  rcases em (b = d) with g | g
  left; congr
  all_goals
  right; intro h; have ⟨_, _⟩ := RsqrtD.mk.inj h; contradiction

theorem eq_zero_of_mul_conj_eq_zero (a: RsqrtD α r) : a * conj a = 0 -> a = 0 := by
  intro h
  replace ⟨h, h₁⟩ := mk.inj h; dsimp at h; clear h₁
  rw [←smul_mul, ←neg_mul_right, smul_neg, ←sub_eq_add_neg] at h
  replace h := sub_eq_zero.mp h
  rcases em (a.imag = 0) with g | g
  rw [g, mul_zero, smul_zero] at h
  rcases of_mul_eq_zero h <;> ext <;> assumption
  have : a.imag ^ 2 ≠ 0 := by
    intro g'; apply g; rw [pown_two] at g'
    rcases of_mul_eq_zero g' <;> assumption
  replace h := congrArg (fun x => x /? (a.imag ^ 2)) h
  rw [smul_def, mul_div?_assoc _ (_ * _), ←pown_two, ←pown_two,
    div?_self, mul_one] at h
  rw [div?_eq_mul_inv?, ←inv?_pown _ _ (by assumption), ←mul_pown] at h
  nomatch NoSolution.sq_ne_r _ h

public theorem magnitude_sq_ne_zero (a: RsqrtD α r) (ha: a ≠ 0) : ofReal (r := r) a.magnitude_sq ≠ 0 := by
  intro h; apply ha
  apply eq_zero_of_mul_conj_eq_zero
  rwa [←magnitude_sq_eq_mul_conj]

public theorem magnitude_sq_ne_zero' (a: RsqrtD α r) (ha: a ≠ 0) : a.magnitude_sq ≠ 0 := by
  intro h; apply ha
  have := magnitude_sq_ne_zero a ha
  rw [h, map_zero] at this; contradiction

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply magnitude_sq_ne_zero <;> invert_tactic)

macro_rules
| `(tactic|invert_tactic_trivial_low_priority) => `(tactic|apply magnitude_sq_ne_zero' <;> invert_tactic)

public instance : CheckedInv? (RsqrtD α r) where
  checked_inv a ha := a.magnitude_sq⁻¹? • a.conj

@[simp] public theorem inv_real (a: RsqrtD α r) (ha: a ≠ 0) : a⁻¹?.real = a.magnitude_sq⁻¹? * a.real := rfl
@[simp] public theorem inv_imag (a: RsqrtD α r) (ha: a ≠ 0) : a⁻¹?.imag = a.magnitude_sq⁻¹? * -a.imag := rfl

public instance : CheckedDiv? (RsqrtD α r) where
  checked_div a b hb := a * b⁻¹?

public instance : CheckedZPow? (RsqrtD α r) where
  checked_pow a n h :=
    match n with
    | (n: ℕ) => a ^ n
    | Int.negSucc (n: ℕ) => a⁻¹? ^ (n + 1)

public instance : GroupWithZeroOps (RsqrtD α r) where
public instance : FieldOps (RsqrtD α r) where

public instance : IsGroupWithZero (RsqrtD α r) where
  div?_eq_mul_inv? _ _ _ := rfl
  powz?_ofNat _ _ := rfl
  powz?_negSucc _ _ _ := rfl
  zero_ne_one h := zero_ne_one (mk.inj h).left
  inv?_mul_cancel a ha := by
    ext <;> dsimp
    · rw [←smul_mul, mul_assoc, mul_assoc, smul_mul,
        ←mul_comm_smul, ←mul_add, ←pown_two,
        ←neg_mul_left, ←pown_two, smul_neg, ←sub_eq_add_neg]
      unfold magnitude_sq
      apply inv?_mul_cancel
    · rw [mul_assoc, mul_assoc, ←mul_add, ←neg_mul_left,
        mul_comm a.imag, add_neg_cancel, mul_zero]

public instance : IsField (RsqrtD α r) where
