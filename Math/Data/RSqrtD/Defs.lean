module

import Math.Tactic.Basic

namespace Math

/-- `RsqrtD α (r: R)` represents the ring
  with pointwise addition, and multiplication given by
  (a, b) * (c, d) = (a * c + r • (b * d), a * d + b * c)

  This is derived by generalizing complex number multiplication
  (a + b i) * (c + d i)
  = a * c + b i * c + a * d i + b i * d i
  = a * c + b i * d i + b i * c + a * d i
  = (a * c + b i * d i) + (b i * c + a * d i)
  = (a * c + (b * d) i ^ 2) + (b * c + a * d) i
  = (a * c + (i ^ 2) • (b * d)) + (b * c + a * d) i

  This can be used to model the complex numbers!
  Hence we will call the first component `real`
  and the second component `imag`.
  -/
@[ext]
public structure RsqrtD (α: Type*) {R: Type*} (r: R) where
  real: α
  imag: α
deriving DecidableEq

namespace RsqrtD

variable {α R: Type*} {r: R}

public instance [Zero α] : Zero (RsqrtD α r) where
  zero := {
    real := 0
    imag := 0
  }

public instance [One α] [Zero α] : One (RsqrtD α r) where
  one := {
    real := 1
    imag := 0
  }

public instance [NatCast α] [Zero α] : NatCast (RsqrtD α r) where
  natCast n := {
    real := n
    imag := 0
  }

public instance [IntCast α] [Zero α] : IntCast (RsqrtD α r) where
  intCast n := {
    real := n
    imag := 0
  }

public instance [Add α] : Add (RsqrtD α r) where
  add a b := {
    real := a.real + b.real
    imag := a.imag + b.imag
  }

public instance [Neg α] : Neg (RsqrtD α r) where
  neg a := {
    real := -a.real
    imag := -a.imag
  }

public instance [Sub α] : Sub (RsqrtD α r) where
  sub a b := {
    real := a.real - b.real
    imag := a.imag - b.imag
  }

public instance [SMul S α] : SMul S (RsqrtD α r) where
  smul s a := {
    real := s • a.real
    imag := s • a.imag
  }

public instance [Add α] [Mul α] [SMul R α] : Mul (RsqrtD α r) where
  mul a b := {
    real := a.real * b.real + r • a.imag * b.imag
    imag := a.real * b.imag + a.imag * b.real
  }

@[simp] public theorem real_zero [Zero α] : (0: RsqrtD α r).real = 0 := rfl
@[simp] public theorem imag_zero [Zero α] : (0: RsqrtD α r).imag = 0 := rfl
@[simp] public theorem real_one [One α] [Zero α] : (1: RsqrtD α r).real = 1 := rfl
@[simp] public theorem imag_one [One α] [Zero α] : (1: RsqrtD α r).imag = 0 := rfl
@[simp] public theorem real_natCast [NatCast α] [Zero α] (n: ℕ) : (n: RsqrtD α r).real = n := rfl
@[simp] public theorem imag_natCast [NatCast α] [Zero α] (n: ℕ) : (n: RsqrtD α r).imag = 0 := rfl
@[simp] public theorem real_intCast [IntCast α] [Zero α] (n: ℤ) : (n: RsqrtD α r).real = n := rfl
@[simp] public theorem imag_intCast [IntCast α] [Zero α] (n: ℤ) : (n: RsqrtD α r).imag = 0 := rfl
@[simp] public theorem real_add [Add α] (a b: RsqrtD α r) : (a + b).real = a.real + b.real := rfl
@[simp] public theorem imag_add [Add α] (a b: RsqrtD α r) : (a + b).imag = a.imag + b.imag := rfl
@[simp] public theorem real_sub [Sub α] (a b: RsqrtD α r) : (a - b).real = a.real - b.real := rfl
@[simp] public theorem imag_sub [Sub α] (a b: RsqrtD α r) : (a - b).imag = a.imag - b.imag := rfl
@[simp] public theorem real_neg [Neg α] (a: RsqrtD α r) : (-a).real = -a.real := rfl
@[simp] public theorem imag_neg [Neg α] (a: RsqrtD α r) : (-a).imag = -a.imag := rfl
@[simp] public theorem real_smul [SMul S α] (s: S) (a: RsqrtD α r) : (s • a).real = s • a.real := rfl
@[simp] public theorem imag_smul [SMul S α] (s: S) (a: RsqrtD α r) : (s • a).imag = s • a.imag := rfl
@[simp] public theorem real_mul [Add α] [Mul α] [SMul R α] (a b: RsqrtD α r) : (a * b).real = a.real * b.real + r • a.imag * b.imag := rfl
@[simp] public theorem imag_mul [Add α] [Mul α] [SMul R α] (a b: RsqrtD α r) : (a * b).imag = a.real * b.imag + a.imag * b.real := rfl
