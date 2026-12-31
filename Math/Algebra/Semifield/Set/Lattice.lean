module

public import Math.Algebra.Semifield.Set.Defs
public import Math.Order.GaloisConnection

namespace Math

namespace Subsemifield

variable [SemifieldOps α] [IsSemifield α]

@[instance_reducible]
public def latticeBuilder : LatticeBuilder (Subsemifield α) α where
  create u hu := {
    toSet := u
    mem_zero := MemZero.copy u hu
    mem_one := MemOne.copy u hu
    mem_inv? := MemInv?.copy u hu
    mem_add := MemAdd.copy u hu
    mem_mul := MemMul.copy u hu
  }
  bot := closure ⊥
  bot_spec s x hx := by
    apply of_mem_closure _ (closure s) _ _ hx
    apply Set.bot_sub

public instance : LatticeBuilder.CompleteLattice (Subsemifield α) := latticeBuilder.instCompleteLattice

end Subsemifield
