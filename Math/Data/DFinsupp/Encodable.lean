module

public import Math.Data.Encodable.Defs
public import Math.Data.DFinsupp.Defs

public import Math.Data.Multiset.Algebra
public import Math.Data.Nat.PrimeFactors

import Math.Tactic.Basic

namespace Math.DFinsupp

variable {ι: Type*} {α: ι -> Type*}
  [∀i, Zero (α i)] [Encodable ι] [∀i, Encodable (α i)]
  [DecidableEq ι] [∀i, DecidableEq (α i)]

structure PrimeEncoding (ι: Type*) (α: ι -> Type*) where
  index: ι
  val : α index

instance : Encodable (PrimeEncoding ι α) where
  encode a := Nat.primesEquiv (encode a.index) ^ encode a.val
  decode n :=
    if hn:n = 0 then .none else
    match (PrimeFactors.of n hn).factors with
    | [(p, v)] =>
      (decode ι p).bind fun index =>
      (decode (α index) v).map fun val =>
      { index, val }
    | _ => .none
  encode_decode a := by
    sorry

public def encode (f: DFinsupp α) : ℕ :=
  f.exact_support.toMultiset.map (fun i =>
    Math.encode (PrimeEncoding.mk i (f i))) |>.prod

public def decode (f: ℕ) : DFinsupp α :=
  if h:f = 0 then 0 else
  let ps := PrimeFactors.of f h
  {
    toFun i :=
      let p := (Nat.primesEquiv (Math.encode i)).val
      let a := ps.factors.find? (fun x => x.fst == p) |>.bind (fun x => Math.decode (α i) x.snd)
      match a with
      | .some x => x
      | .none => 0
    support := .mk {
      val := .mk (ps.factors.filterMap fun x => Math.decode ι x.fst)
      property := by
        intro i hi
        replace hi : i ∉ List.filterMap _ _ := hi
        rw [List.mem_filterMap, not_exists] at hi
        let p := (Nat.primes (Encoding.mk i).encoding).val
        have (v: ℕ) := (hi (p, v))
        simp [and_comm, not_and] at this
        sorry
    }
  }

instance : Encodable (DFinsupp α) where
  encode := encode
  decode := .some ∘ decode
  encode_decode a := by
    dsimp; congr
    sorry
