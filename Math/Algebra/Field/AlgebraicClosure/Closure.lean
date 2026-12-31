module

public import Math.Algebra.Field.AlgebraicClosure.Defs

import Math.Algebra.Field.AlgebraicClosure.Lemmas
import Math.Algebra.Semiring.Ideal.Maximal
import Math.Order.Zorn

namespace Math

open Classical

variable (F: Type u) [FieldOps F] [IsField F]

structure Extension where
  E: Type u
  [ops: FieldOps E]
  [field: IsField E]
  [ext: FieldExtension F E]
  [alg: IsAlgebraicFieldExtension F E]

attribute [coe] Extension.E

instance : CoeSort (Extension F) (Type u) where
  coe := Extension.E

instance (E: Extension F) : FieldOps E := E.ops
instance (E: Extension F) : IsField E := E.field
instance (E: Extension F) : FieldExtension F E := E.ext
instance (E: Extension F) : IsAlgebraicFieldExtension F E := E.alg

variable {F} in
class Extension.le (A B: Extension F) extends FieldExtension A B, IsAlgebraicFieldExtension A B where
  tower (x: F): algebraMap A (algebraMap F x: A) = (algebraMap F x: B)

instance : LE (Extension F) where
  le A B := Nonempty (A.le B)

instance : LT (Extension F) where
  lt A B := A ≤ B ∧ ¬B ≤ A

instance : IsPreorder (Extension F) where
  lt_iff_le_and_not_ge := Iff.rfl
  refl _ := ⟨{
    toFieldExtension := inferInstance
    toIsAlgebraicFieldExtension := inferInstance
    tower _ := rfl
  }⟩
  htrans | ⟨f⟩, ⟨g⟩ => ⟨{
    toFieldExtension := g.toFieldExtension.comp f.toFieldExtension
    toIsAlgebraicFieldExtension := IsAlgebraicFieldExtension.comp g.toFieldExtension f.toFieldExtension
    tower _ := by
      rw [←g.tower, ←f.tower]
      rfl
  }⟩

theorem closure_exists (F: Type u) [FieldOps F] [IsField F] : ∃(E: Extension F), IsAlgebraicClosure F E ∧ ∀e: Extension F, E ≤ e -> e ≤ E := by
  have ⟨m, hm⟩ := Zorn.preorder (α := Extension F) ?_
  · sorry
  · suffices ∀U: Set (Extension F), U.IsChain (· ≤ ·) -> U.Nonempty -> U.boundedAbove by
      intro U hU
      by_cases hu:U.Nonempty; apply this; assumption; assumption
      rw [Set.not_nonempty] at hu; subst U
      exists { E := F }; nofun
    intro U hU Une
    sorry

-- theorem closure_unique  :
