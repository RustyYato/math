module

public import Math.Algebra.Field.Defs.Basic
public import Math.Algebra.Algebra.Defs.Basic

namespace Math

public class FieldExtension (A B: Type*) [FieldOps A] [FieldOps B] [IsField A] [IsField B]
  extends SMul A B, AlgebraMap A B, IsAlgebra A B where

@[expose] section
namespace FieldExtension

public instance id (F: Type*) [FieldOps F] [IsField F] : FieldExtension F F where

@[instance_reducible]
public def comp
  [FieldOps A] [IsField A]
  [FieldOps B] [IsField B]
  [FieldOps C] [IsField C]
  (f: FieldExtension B C) (g: FieldExtension A B) : FieldExtension A C where
  smul a c := (algebraMap A a: B) • c
  toRingHom := (algebraMap B).comp (algebraMap A)
  commutes a c := by apply commutes (R := B)
  smul_def a c := by apply smul_def (R := B)
