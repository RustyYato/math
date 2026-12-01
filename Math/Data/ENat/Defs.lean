module

public import Math.Algebra.Semiring.Defs.Basic

import Math.Tactic.Basic

namespace Math

public inductive ENat where
| inf
| natCast (n: ℕ)

@[expose] section

namespace ENat

scoped notation "∞" => ENat.inf

public instance : NatCast ENat where
  natCast := .natCast

@[simp] public theorem natCast_eq (n: ℕ) : natCast n = n := rfl

public instance : Zero ENat where
  zero := (0: ℕ)
public instance : One ENat where
  one := (1: ℕ)

public def add : ENat -> ENat -> ENat
| .inf, _ => .inf
| _, .inf => .inf
| (n: ℕ), (m: ℕ) => (n + m: ℕ)

public def mul : ENat -> ENat -> ENat
| 0, _
| _, 0 => 0
| .inf, _
| _, .inf => .inf
| (n: ℕ), (m: ℕ) => (n * m: ℕ)

public instance : Add ENat := ⟨add⟩
public instance : Mul ENat := ⟨mul⟩

public def pow : ENat -> ℕ -> ENat
| _, 0 => 1
| .inf, _ + 1 => .inf
| (n: ℕ), m + 1 => (n ^ (m + 1): ℕ)

public instance : Pow ENat ℕ where
  pow := pow
public instance : SMul ℕ ENat where
  smul n m := n * m

public instance : IsAddComm ENat where
  add_comm n m := match n, m with
  | .inf, .inf
  | .inf, (n: ℕ)
  | (n: ℕ), .inf => rfl
  | (n: ℕ), (m: ℕ) => congrArg natCast (add_comm _ _)

def mul_cases
  {motive: ENat -> Sort*}
  (inf: motive .inf)
  (zero: motive 0)
  (succ: ∀n, motive (n + 1: ℕ))
  : ∀x, motive x
| .inf => inf
| 0 => zero
| (_ + 1: ℕ) => succ _

public instance : IsComm ENat where
  mul_comm n m := by
    cases n using mul_cases <;>
    cases m using mul_cases
    any_goals rfl
    apply congrArg natCast (mul_comm _ _)

public instance : IsLawfulZeroMul ENat where
  mul_zero a := by cases a using mul_cases <;> rfl
  zero_mul _ := rfl
public instance : IsLawfulZero ENat where
  add_zero a := by cases a <;> rfl
  zero_add a := by cases a; rfl; exact congrArg natCast (zero_add _)
public instance : IsLawfulOne ENat where
  mul_one a := by cases a using mul_cases; rfl; rfl; apply congrArg natCast (mul_one _)
  one_mul a := by cases a using mul_cases; rfl; rfl; apply congrArg natCast (one_mul _)

public instance : IsLeftDistrib ENat where
  mul_add k a b := by
    cases k using mul_cases <;> cases a using mul_cases <;> cases b using mul_cases
    any_goals rfl
    apply congrArg natCast (mul_add _ _ _)
    apply congrArg natCast (mul_add _ _ _)
public instance : IsLawfulNSMul ENat where
  zero_nsmul _ := zero_mul _
  succ_nsmul a n := by
    show (n + 1) * a = n * a + a
    rw [add_mul, one_mul]

public instance : IsAddMonoidWithOne ENat where
  add_assoc a b c := by
    cases a <;> cases b <;> cases c
    any_goals rfl
    all_goals apply congrArg natCast (add_assoc _ _ _)
  natCast_zero := rfl
  natCast_succ _ := rfl

public instance : IsSemiring ENat where
  mul_assoc a b c := by
    cases a using mul_cases <;> cases b using mul_cases <;> cases c using mul_cases
    any_goals rfl
    all_goals apply congrArg natCast (mul_assoc _ _ _)
  pown_zero _ := rfl
  pown_succ a n := by
    cases a using mul_cases <;> cases n
    any_goals rfl
    rename_i n m
    show natCast _ = (natCast _) * (natCast _)
    dsimp; rw [←natCast_mul]
    rfl
