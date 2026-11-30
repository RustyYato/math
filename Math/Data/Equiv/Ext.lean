module

public import Math.Data.Equiv.Defs
public import Math.Data.Embedding.Defs
public import Math.Data.Surjection.Defs
public import Math.Data.Bijection.Defs

namespace Math.Equiv

@[expose] public def toBijection (f: α ≃ β) : Bijection α β where
  toFun := f.toFun
  injective := f.rightInv.injective
  surjective := f.symm.rightInv.surjective

public instance [EquivLike F α β] : EmbeddingLike F α β where
  coeInjective f := (Equiv.coe f).inj
public instance [EquivLike F α β] : SurjectionLike F α β where
  coeSurjection f := (Equiv.coe f).surj
