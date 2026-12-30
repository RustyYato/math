module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Algebra.Defs.Basic

namespace Math

public class FieldExtension (A B: Type*) [FieldOps A] [FieldOps B] [IsField A] [IsField B]
  extends SMul A B, AlgebraMap A B, IsAlgebra A B where
