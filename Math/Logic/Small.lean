module

public import Math.Data.Equiv.Defs
public import Math.Data.Bijection.Defs
public import Math.Data.Surjection.Defs
public meta import Math.Tactic.Basic

import Math.Data.Equiv.Basic
import Math.Data.Bijection.Basic
import Math.Data.Equiv.Ext

namespace Math

@[pp_with_univ]
public class inductive Small.{u, v} (α: Type v) : Prop
| intro (β: Type u) (emb: α ↪ β)

@[pp_with_univ]
public class UnivLE.{u, v} : Prop where
  forall_small: ∀α: Type u, Small.{v} α

export UnivLE (forall_small)

namespace Small

public theorem exists_embedding (α: Type v) [h: Small.{u} α] : ∃β: Type u, Nonempty (α ↪ β) := by
  cases h with | _ β emb =>
  exact ⟨β, ⟨emb⟩⟩

public theorem exists_bij (α: Type v) [Small.{u} α] : ∃β: Type u, Nonempty (Bijection α β) := by
  have ⟨β, ⟨emb⟩⟩ := exists_embedding α
  exact ⟨Set.range emb, ⟨Bijection.range emb⟩⟩

public theorem exists_equiv (α: Type v) [Small.{u} α] : ∃β: Type u, Nonempty (α ≃ β) := by
  have ⟨β, ⟨bij⟩⟩ := exists_bij α
  exact ⟨β, ⟨Equiv.ofBij bij⟩⟩

public theorem lift.{w, u, v} [h: Small.{u, v} α] : Small.{max u w, v} α :=
  have ⟨β, emb⟩ := h
  .intro (ULift.{w} β) (emb.trans (Embedding.coe Equiv.ulift.symm))

public instance (priority := 100) uinc [h: Small.{u, v} α] : Small.{u + 1, v} α := lift.{u + 1, u, v}
public instance id : Small.{v, v} α := .intro α (Embedding.id _)

public instance ofUnivLe.{u, v} [UnivLE.{u, v}] : Small.{v, u} α := forall_small _

public theorem trans_univ_le.{v, u, w} (α: Type v) [UnivLE.{u, w}] [h: Small.{u} α] : Small.{w} α :=
  have ⟨β, eqv⟩ := h
  have ⟨γ, eqv'⟩ : Small.{w, u} β := inferInstance
  .intro γ (eqv.trans eqv')

public theorem comap [hs: Small.{u} α] (h: β ↪ α) : Small.{u} β :=
  have ⟨γ, hs⟩ := hs
  .intro γ (h.trans hs)

public theorem map [hs: Small.{u} α] (h: α ≃ β) : Small.{u} β :=
  comap (h.symm: _ ↪ α)

public instance small_ulift (α : Type u) [Small.{v} α] : Small.{v} (ULift α) :=
  map Equiv.ulift.symm

public instance small_plift (α : Type u) [Small.{v} α] : Small.{v} (PLift α) :=
  map Equiv.plift.symm

public instance small_type : Small.{max (u + 1) v} (Type u) := lift

public theorem of_embed [h: Small.{u} β] (f: α ↪ β) : Small.{u} α := by
  obtain ⟨γ, h⟩ := h
  exact .intro γ (f.trans h)

public theorem of_surj [Small.{u} α] (f: Surjection α β) : Small.{u} β := by
  have ⟨γ, ⟨h⟩⟩ := exists_equiv α
  exists γ -> Prop
  refine { toFun b g := f (h.symm g) = b, injective := ?_ }
  intro a b a_eq_b; dsimp at a_eq_b
  replace a_eq_b := congrFun a_eq_b
  obtain ⟨a, rfl⟩ := f.surj a
  obtain ⟨b, rfl⟩ := f.surj b
  simpa only [Equiv.apply_symm, eq_iff_iff, true_iff] using a_eq_b (h a)

end Small

namespace UnivLE

public instance refl : UnivLE.{u, u} where
  forall_small := inferInstance

public theorem max.{u, v} : UnivLE.{u, max u v} where
  forall_small _ := Small.lift
public theorem trans.{u, v, w} [UnivLE.{u, v}] [UnivLE.{v, w}] : UnivLE.{u, w} where
  forall_small _ := Small.trans_univ_le _

public instance : UnivLE.{0, u} := max
-- public instance (priority := 500) : UnivLE.{u, u + 1} := max.{u, u + 1}
public instance [UnivLE.{max u v, v}] : UnivLE.{u, v} :=
  have := max.{u, v}; trans
public theorem succ [UnivLE.{u, v}] : UnivLE.{u, v + 1} := trans.{u, v, v + 1}

example : UnivLE.{v, max v u} := inferInstance
example : UnivLE.{v, max u v} := inferInstance
example : UnivLE.{u, max v u} := inferInstance
example : UnivLE.{u, max u v} := inferInstance
example : UnivLE.{u, u + 32} := inferInstance
example : UnivLE.{2, 5} := inferInstance
example {α: Type u} : Small.{max u v, u} α := inferInstance

end UnivLE

noncomputable opaque ShrinkRepr (α: Type v) [Small.{u} α] : Σβ: Type u, β ≃ α :=
  Classical.choice <| by
    have ⟨β, ⟨hb⟩⟩ := Small.exists_equiv α
    exact ⟨β, hb.symm⟩

public def Shrink (α: Type v) [Small.{u} α] : Type u := (ShrinkRepr α).fst

unsafe def Equiv.runtime_shrink (α: Type v) [Small.{u} α] : Shrink α ≃ α where
  toFun a := ULift.down.{max u v} (cast lcProof (ULift.up.{max u v} a))
  invFun a := ULift.down.{max u v} (cast lcProof (ULift.up.{max u v} a))
  leftInv := lcProof
  rightInv := lcProof

@[implemented_by Equiv.runtime_shrink]
public def Equiv.shrink (α: Type v) [Small.{u} α] : Shrink α ≃ α := (ShrinkRepr α).snd
