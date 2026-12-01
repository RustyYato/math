module

public import Math.Data.Encodable.Defs
public import Math.Data.Finite.Defs

namespace Math

@[instance_reducible]
public def Encodable.ofFinite [DecidableEq α] [f: FiniteEncodable α] : Encodable α where
  encode a := f.toEquiv.symm a
  decode i :=
    if hi:i < f.card then
      .some (f.toEquiv _ ⟨i, hi⟩)
    else
      .none
  encode_decode a := by
    rw [dite_eq_left]
    simp; simp

public instance [DecidableEq α] [h: Finite α] : Countable α :=
  match h with
  | .intro _ h =>
  let f := (FiniteEncoder.noInv h).toEquiv.symm
  .intro {
    toFun i := f i
    injective := by
      apply Function.Injective.comp
      intro _ _; apply Fin.val_inj.mp
      exact f.inj
  }
