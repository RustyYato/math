module

public import Math.Algebra.Algebra.Defs.Basic
public import Math.Algebra.Congruence.Defs

namespace Math

variable
  {C R: Type*} [RelLike C R]
  [SemiringOps R] [SemiringOps S]
  [IsSemiring R] [IsSemiring S] [IsAddCon C R] [IsMulCon C R]
  [SMul S R] [AlgebraMap S R] [IsAlgebra S R]
  (c: C)

public instance : IsSMulCon C S R where
  resp_smul c s {a b} h := by
    rw [smul_def, smul_def]
    apply resp_mul
    apply refl
    assumption
