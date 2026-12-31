module

public import Math.Algebra.Field.Set.Defs
public import Math.Order.GaloisConnection

namespace Math

namespace Subfield

variable [FieldOps α] [IsField α]

@[instance_reducible]
public def latticeBuilder : LatticeBuilder (Subfield α) α where
  create u hu := {
    toSet := u
    mem_zero := MemZero.copy u hu
    mem_one := MemOne.copy u hu
    mem_neg := MemNeg.copy u hu
    mem_inv? := MemInv?.copy u hu
    mem_add := MemAdd.copy u hu
    mem_mul := MemMul.copy u hu
  }
  bot := closure ⊥
  bot_spec s x hx := by
    apply of_mem_closure _ (closure s) _ _ hx
    apply Set.bot_sub

public instance : LatticeBuilder.CompleteLattice (Subfield α) := latticeBuilder.instCompleteLattice

end Subfield
