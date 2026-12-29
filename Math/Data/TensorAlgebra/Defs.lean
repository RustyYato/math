module

public import Math.Data.FreeAlgebra.Defs
public import Math.Algebra.RingQuot.Algebra

import Math.Algebra.Semiring.Defs.OfEquiv

namespace Math

variable (R V: Type*) in
public inductive TensorAlgebra.Rel
  [SemiringOps R] [IsSemiring R]
  [SMul R V] [Add V] : FreeAlgebra R V -> FreeAlgebra R V -> Prop where
| smul (r: R) (v: V) : Rel (FreeAlgebra.ι R (r • v)) (r • FreeAlgebra.ι R v)
| add (a b: V) : Rel (FreeAlgebra.ι R (a + b)) (FreeAlgebra.ι R a + FreeAlgebra.ι R b)

public structure TensorAlgebra (R V: Type*) [SemiringOps R] [IsSemiring R] [SMul R V] [Add V] where
  ofQuot :: toQuot : RingQuot (TensorAlgebra.Rel R V)

namespace TensorAlgebra

section

variable (R: Type*) [SemiringOps R] [IsSemiring R] [SMul R V] [Add V]

variable {R} in
@[expose] public def eqv : RingQuot (TensorAlgebra.Rel R V) ≃ TensorAlgebra R V where
  toFun := ofQuot
  invFun := toQuot
  leftInv _ := rfl
  rightInv _ := rfl

public instance : SemiringOps (TensorAlgebra R V) where
  zero := ⟨0⟩
  one := ⟨1⟩
  natCast n := ⟨n⟩
  add a b := ⟨a.toQuot + b.toQuot⟩
  mul a b := ⟨a.toQuot * b.toQuot⟩
  toNSMul := ⟨fun n a => ⟨n • a.toQuot⟩⟩
  toPowN := ⟨fun a n => ⟨a.toQuot ^ n⟩⟩
public instance : IsSemiring (TensorAlgebra R V) := OfEquiv.instIsSemiring eqv

variable {R} in
@[expose] public def ringEquiv : RingQuot (TensorAlgebra.Rel R V) ≃+* TensorAlgebra R V where
  toFun := ofQuot
  invFun := toQuot
  leftInv _ := rfl
  rightInv _ := rfl
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

public instance : AlgebraMap R (TensorAlgebra R V) where
  toRingHom := ringEquiv.toRingHom.comp <| algebraMap R

public instance : SMul R (TensorAlgebra R V) where
  smul r a := ⟨r • a.toQuot⟩

public instance : IsAlgebra R (TensorAlgebra R V) where
  smul_def _ _ := rfl
  commutes r a := by
    apply eqv.symm.inj
    apply commutes

public def ι : V →ₗ[R] TensorAlgebra R V where
  toFun v := ⟨RingQuot.mk _ (FreeAlgebra.ι R v)⟩
  map_add a b := by
    congr 1; apply RingQuot.sound
    apply Rel.add
  map_smul s a := by
    congr 1; apply RingQuot.sound
    apply Rel.smul

@[elab_as_elim, induction_eliminator]
public theorem induction
  {motive: TensorAlgebra R V -> Prop}
  (ι: ∀v, motive (ι R v))
  (algebraMap: ∀(r: R), motive (algebraMap R r))
  (add: ∀a b, motive a -> motive b -> motive (a + b))
  (mul: ∀a b, motive a -> motive b -> motive (a * b))
  (t: TensorAlgebra R V) : motive t := by
  obtain ⟨t⟩ := t
  induction t with | _ t =>
  induction t with
  | ι t => apply ι
  | algebraMap t => apply algebraMap
  | add _ _ iha ihb => apply add _ _ iha ihb
  | mul _ _ iha ihb => apply mul _ _ iha ihb

variable [SMul R T] [SemiringOps T] [IsSemiring T]
  [AlgebraMap R T] [IsAlgebra R T]

def preLift (f: V →ₗ[R] T) : TensorAlgebra R V →+* T :=
  (RingHom.comp · ringEquiv.symm.toRingHom) <|
  RingQuot.lift (r := TensorAlgebra.Rel R V) {
    val := FreeAlgebra.lift R f |>.toRingHom
    property := by
      intro a b h; cases h
      · rename_i r v
        change FreeAlgebra.lift R f (FreeAlgebra.ι R (r • v)) =
          FreeAlgebra.lift R f (r • FreeAlgebra.ι R (v))
        rw [FreeAlgebra.lift_ι, map_smul, map_smul, FreeAlgebra.lift_ι]
      · rename_i a b
        change FreeAlgebra.lift R f (FreeAlgebra.ι R (a + b)) =
          FreeAlgebra.lift R f (FreeAlgebra.ι R a + FreeAlgebra.ι R b)
        rw [map_add]; iterate 3 rw [FreeAlgebra.lift_ι]
        rw [map_add]
  }

theorem preLift_ι (f: V →ₗ[R] T) (v: V) : preLift R f (ι R v) = f v := by
  unfold preLift; dsimp
  change RingQuot.lift _ (RingQuot.mk _ _) = _
  rw [RingQuot.lift_mk]; apply FreeAlgebra.lift_ι

theorem preLift_algebraMap (f: V →ₗ[R] T) (r: R) : preLift R f (algebraMap R r) = algebraMap R r := by
  unfold preLift; dsimp
  change RingQuot.lift _ (RingQuot.mk _ (algebraMap R r)) = _
  rw [RingQuot.lift_mk]; apply map_algebraMap (FreeAlgebra.lift _ _)

public def lift : (V →ₗ[R] T) ≃ (TensorAlgebra R V →ₐ[R] T) where
  toFun f := {
    toRingHom := preLift R f
    map_smul k a := by
      change preLift _ _ _ = k • preLift _ _ _
      rw [smul_def, smul_def, map_mul, preLift_algebraMap]
  }
  invFun f := f.toLinear.comp (ι R)
  leftInv f := by
    ext a; dsimp
    change preLift R _ _ = _
    induction a with
    | algebraMap r => rw [preLift_algebraMap, map_algebraMap]
    | add => rw [map_add, map_add]; congr
    | mul => rw [map_mul, map_mul]; congr
    | ι v => rw [preLift_ι]; rfl
  rightInv f := by
    ext a; dsimp
    apply preLift_ι

@[simp] public theorem lift_ι (f: V →ₗ[R] T) (v: V) : lift R f (ι R v)  = f v := preLift_ι _ _ _

end
