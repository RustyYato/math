module

public import Math.Algebra.Algebra.Congruence
public import Math.Algebra.RingQuot.Defs

namespace Math.RingQuot

variable
  {S α: Type*}
  {r: α -> α -> Prop}
  [SemiringOps S] [IsSemiring S]
  [SemiringOps α] [IsSemiring α]
  [SMul S α] [AlgebraMap S α] [IsAlgebra S α]

public instance : SMul S (RingQuot r) where
  smul s a := ⟨s • a.toQuot⟩

public instance : AlgebraMap S (RingQuot r) where
  toRingHom := (RingQuot.mk _).comp (algebraMap S)

@[simp] public theorem mk_smul (s: S) (a: α) : s • mk r a = mk r (s • a) := rfl

omit [IsSemiring S] [SMul S α] [IsAlgebra S α] in
public theorem algebraMap_def (s: S) : algebraMap S s = mk r (algebraMap S s) := rfl

public instance : IsAlgebra S (RingQuot r) where
  smul_def s a := by
    induction a with | _ a =>
    rw [algebraMap_def, mk_smul, smul_def, map_mul]
  commutes s a := by
    induction a with | _ a =>
    rw [algebraMap_def, ←map_mul, ←map_mul, mul_comm]
