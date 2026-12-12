module

public import Math.Data.Finite.Defs
public import Math.Data.ZMod.Defs

import Math.Data.Finite.Order.Defs
import Math.Data.Finite.Collect.Defs

namespace Math.ZMod

public instance [NeZero n] : FiniteEncodable (ZMod n) := FiniteEncodable.ofEquivFin ((ZMod.equiv_fin n).symm)
public instance [NeZero n] : Fintype (ZMod n) := Fintype.ofEncoding _
public instance [NeZero n] : Finite (ZMod n) := inferInstance

public instance infinite : Infinite (ZMod 0) :=
   Infinite.of_surj (β := ℤ) {
    toFun := ZMod.equiv_int
    surjective := ZMod.equiv_int.surj
   }
