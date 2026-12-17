module

public import Math.Data.Equiv.Defs
public import Math.Data.Embedding.Defs
public import Math.Data.Surjection.Defs
public import Math.Data.Bijection.Defs

import Math.Logic.UniqueChoice

namespace Math

namespace Bijection

theorem inv_exists_unique (f: Bijection α β) (b: β) : exists_unique (fun a => f a = b) := by
  obtain ⟨a, rfl⟩ := f.surj b
  exists a; apply And.intro rfl
  intro _ h
  exact f.inj h.symm

public noncomputable def inv (f: Bijection α β) (b: β) : α :=
  Classical.unique_choose (f.inv_exists_unique b)

public theorem apply_inv (f: Bijection α β) : f (f.inv b) = b := by
  apply Classical.unique_choose_spec (f.inv_exists_unique b)

end Bijection

namespace Equiv

@[expose] public def toBijection (f: α ≃ β) : Bijection α β where
  toFun := f.toFun
  injective := f.rightInv.injective
  surjective := f.symm.rightInv.surjective

public instance [EquivLike F α β] : EmbeddingLike F α β where
  coeInjective f := (Equiv.coe f).inj
public instance [EquivLike F α β] : SurjectionLike F α β where
  coeSurjection f := (Equiv.coe f).surj

@[expose] public noncomputable def ofBij (f: Bijection α β) : α ≃ β where
  toFun := f
  invFun := f.inv
  leftInv x := by rw [f.apply_inv]
  rightInv x := by apply f.inj; rw [f.apply_inv]
