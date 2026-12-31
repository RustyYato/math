module

public import Math.Data.Finite.Choice
public import Math.Data.Equiv.Fin.Pi
public import Math.Data.Equiv.Basic
public import Math.Data.Finite.Dependent

namespace Math

public def congr_pi
  {α α': Type*} [Finite α'] [DecidableEq α']
  {β: α-> Type*} {β': α'-> Type*}
  (f: α' ≃ α)
  (g: ∀a, Bijection (β (f a)) (β' a)) : Bijection (∀i, β i) (∀i, β' i) where
  toFun x i := g _ (x (f i))
  injective := by
    intro x y h; replace h := congrFun h; dsimp at h
    ext i
    rw [←f.symm_apply i]
    apply (g _).inj
    apply h
  surjective x := by
    have ⟨y, hy⟩ := Finite.choice (fun i => (g i).surj (x i))
    exists fun i => cast (by simp) (y (f.symm i))
    ext i; dsimp
    rw [show cast _ (y (f.symm (f i))) = y i from ?_, hy]
    apply eq_of_heq; apply (cast_heq _ _).trans
    congr; simp

variable {ι: Type u} {α: ι -> Type v} [DecidableEq ι]

namespace FiniteEncodable

variable [fi: FiniteEncodable ι] [fa: ∀i, FiniteEncodable (α i)]

public instance : FiniteEncodable (∀i, α i) where
  card := (∏i, card (α i))
  toPre :=
    have fi := fi.toPre
    have fa (i) := (fa i).toPre
    let bij : Bijection (Fin (∏i, card (α i))) (∀i, α i) :=
      Equiv.fin_cast (by apply prod_eqv) |>.toBijection.trans
      (Equiv.finPi (card ι) (fun i => card (α (fi.toEquiv i)))).toBijection
        |>.trans (congr_pi fi.toEquiv.symm (fun i => cast (by congr 4 <;> simp) (fa i).toBijection))
    match FiniteEncodable.Selection.select (fun i => card (α (fi.toEquiv i))) with
    | .all_eq c heq =>
      if hinv:fi.HasInv ∧ ∀i, FiniteEncoder.HasInv (fa i) then
        .hasInv <|
          Equiv.fin_cast (by apply prod_eqv) |>.trans
            (Equiv.finPi (card ι) (fun i => card (α (fi.toEquiv i))))
            |>.trans (Equiv.congr_pi (fi.toEquiv' hinv.left) (fun i =>
            cast (by
              congr 2
              cases fi; nomatch hinv.left
              rfl) <| (fa (fi.toEquiv i)).toEquiv' (hinv.right _)))
      else
        .noInv bij
    | .has_ne => .noInv bij

public instance {α β: Type*} [DecidableEq α] [fa: FiniteEncodable α] [fb: FiniteEncodable β] : FiniteEncodable (α -> β) where
  card := card β ^ card α
  toPre :=
    have fa := fa.toPre
    let bij : Bijection (Fin (card β ^ card α)) (α -> β) :=
      (Equiv.finFunc (card α) (card β)).toBijection
        |>.trans (congr_pi fa.toEquiv.symm (fun i => cast (by congr 4 <;> simp) fb.toBijection))

    if hinv:fa.HasInv ∧ fb.toPre.HasInv  then
      .hasInv <|
          (Equiv.finFunc (card α) (card β))
          |>.trans (Equiv.congr_func (fa.toEquiv' hinv.left) (fb.toPre.toEquiv' hinv.right))
    else
      .noInv bij

end FiniteEncodable

namespace Fintype

section

variable [fi: Fintype ι] [fa: ∀i, Fintype (α i)]

public instance : Fintype (∀i, α i) :=
  recOnSubsingleton ι
  fun _fi => choose_squash (fun i => (fa i).encoding) |>.lift
  fun _fa => Fintype.ofEncoding _

public instance {α β: Type*} [DecidableEq α] [fa: Fintype α] [fb: Fintype β] : Fintype (α -> β) :=
  recOnSubsingleton α fun _fa =>
  recOnSubsingleton β fun _fb =>
  Fintype.ofEncoding _

end

@[simp] public theorem card_pi [fi: Fintype ι] [fa: ∀i, Fintype (α i)] (ft: Fintype (∀i, α i)) : ft.card = ∏i, card (α i) := by
  rw [Subsingleton.allEq ft instForall]
  induction fi with | _ card fi =>
  induction fi using Squash.ind with | _ fi =>
  conv => {
    lhs; unfold Fintype.card instForall recOnSubsingleton
  }
  dsimp [Squash.mk, Quotient.recOnSubsingleton, Quot.recOnSubsingleton, Quot.rec]
  let fi' : Fintype ι := ⟨_, Squash.mk fi⟩
  generalize choose_squash (fun i => encoding (α i)) = S
  induction S using Squash.ind with | _ S =>
  change ∏_, _ = _; congr; ext i
  induction fa i with | _ c' fa' =>
  induction fa' using Squash.ind with | _ fa' =>
  apply FiniteEncoder.card_eq
  exact (S i).toPre
  exact fa'

@[simp] public theorem card_func {α β: Type*} [DecidableEq α] [Fintype α] [Fintype β] (ft: Fintype (α -> β)) : ft.card = card β ^ card α := by
  rw [card_pi, prod_const]

end Fintype

namespace Finite

public instance [fi: Finite ι] [fa: ∀i, Finite (α i)] : Finite (∀i, α i) := by
  let _x := fi
  induction fi with | _ ci fi =>
  replace fi := (FiniteEncoder.noInv fi).toEquiv
  have ⟨ca, f⟩ := Finite.choice (α := fun _ => ℕ) (P := fun i a => Nonempty (Bijection (Fin a) (α (fi i)))) ?_
  replace ⟨f⟩ := Finite.choose f
  exists ∏i, ca i
  refine (Equiv.finPi ci (fun i => ca i)).toBijection
      |>.trans (congr_pi fi.symm (fun i => cast (by simp) (f (fi.symm i))))
  intro i
  obtain ⟨c, hc⟩ := fa (fi i)
  exists c
  exact ⟨hc⟩

end Finite
