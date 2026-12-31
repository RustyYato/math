module

public import Math.Algebra.Field.AlgebraicClosure.Defs

import Math.Algebra.Semiring.Ideal.Maximal

namespace Math

variable (F: Type u) [FieldOps F] [IsField F]

structure Extension where
  E: Type u
  [ops: FieldOps E]
  [field: IsField E]
  [ext: AlgebraicFieldExtension F E]

attribute [coe] Extension.E

instance : CoeSort (Extension F) (Type u) where
  coe := Extension.E

instance (E: Extension F) : FieldOps E := E.ops
instance (E: Extension F) : IsField E := E.field
instance (E: Extension F) : AlgebraicFieldExtension F E := E.ext

instance : LE (Extension F) where
  le A B := Nonempty (AlgebraicFieldExtension A B)

instance : LE (Extension F) where
  le A B := Nonempty (AlgebraicFieldExtension A B)
