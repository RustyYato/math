module

public import Math.Data.Finite.Choice
public import Math.Data.Equiv.Fin.Sigma
public import Math.Data.Equiv.Basic
public import Math.Data.Finite.Dependent

namespace Math

variable {ι: Type*} {α: ι -> Type*}

namespace FiniteEncodable

variable [fi: FiniteEncodable ι] [fa: ∀i, FiniteEncodable (α i)]

public instance [fi: FiniteEncodable ι] [fa: ∀i, FiniteEncodable (α i)] : FiniteEncodable (Σi, α i) where
  card := ∑i, card (α i)
  toPre :=
  have fi := fi.toPre
  have fa (i) := (fa i).toPre
  let bij : Bijection (Fin (∑i, card (α i))) (Σi, α i) :=
    Equiv.fin_cast (by apply sum_bij) |>.toBijection.trans
    (Equiv.finSigma (card ι) (fun i => card (α (fi.toBijection i)))).toBijection
      |>.trans (Bijection.congr_sigma fi.toBijection (fun i => (fa _).toBijection))
    match Selection.select (fun i => card (α (fi.toBijection i))) with
    | .all_eq c heq =>
      if hinv:fi.HasInv ∧ ∀i, FiniteEncoder.HasInv (fa i) then
        .hasInv <|
          Equiv.fin_cast (by apply sum_bij) |>.trans
            (Equiv.finSigma (card ι) (fun i => card (α (fi.toBijection i))))
            |>.trans (Equiv.congr_sigma (fi.toEquiv' hinv.left) (fun i =>
            cast (by
              congr 2
              cases fi; nomatch hinv.left
              rfl) <| (fa (fi.toBijection i)).toEquiv' (hinv.right _)))
      else
        .noInv bij
    | .has_ne => .noInv bij

end FiniteEncodable

namespace Fintype

variable [fi: Fintype ι] [fa: ∀i, Fintype (α i)]

public instance [fi: Fintype ι] [fa: ∀i, Fintype (α i)] : Fintype (Σi, α i) :=
  recOnSubsingleton ι
  fun fi => choose_squash (fun i: Fin fi.card => (fa (fi.toBijection _ i)).encoding) |>.lift
  fun fa =>
    match fi, fa with
    | .mk card fi, fa =>
    match fi, fa with
    | .noInv fi, fa =>
      let A := (Σi: Fin card, (α (fi i)))
      have _fa (i: Fin card) : FiniteEncodable (α (fi i)) := fa i
      have := Fintype.ofEncoding (Σi: Fin card, (α (fi i)))
      ofBijection (α := A) (Bijection.congr_sigma fi (fun i => Bijection.id (α (fi i))))
    | .hasInv fi, fa =>
      let A := (Σi: Fin card, (α (fi i)))
      have _fa (i: Fin card) : FiniteEncodable (α (fi i)) := fa i
      have := Fintype.ofEncoding (Σi: Fin card, (α (fi i)))
      ofEquiv (α := A) (Equiv.congr_sigma fi (fun i => Equiv.id (α (fi i))))

@[simp] public theorem card_sigma {ft: Fintype (Σi, α i)} : ft.card = ∑i, card (α i) := by
  induction fi using ind' with | _ enc =>
  apply Eq.trans
  change card _ = FiniteEncodable.card (Σi: Fin enc.card, Fin (card (α (enc.toBijection _ i))))
  · induction ft.2 using Squash.ind with | _ ft' =>
    have ⟨enc'⟩ := Finite.choose (fun i: Fin enc.card => nonempty_encoding (α (enc.toBijection _ i)))
    apply FiniteEncoder.card_eq
    exact ft'
    let : FiniteEncodable ((i : Fin (FiniteEncodable.card ι)) × Fin (card (α ((FiniteEncodable.toBijection ι) i)))) :=
      inferInstance
    apply (this.ofBijection _).toPre
    refine Bijection.congr_sigma ?_ ?_
    · exact enc.toBijection _
    · intro i; clear this
      apply (enc' i).toBijection.comp
      apply Equiv.toBijection
      apply Equiv.fin_cast
      apply FiniteEncoder.card_eq' (α := (α (enc.toBijection _ i)))
      · induction fa (enc.toBijection _ i) using ind' with | _ ft =>
        exact ⟨ft.toPre⟩
      · exact ⟨(enc' i).toPre⟩
  · change ∑_, _ = _
    dsimp; rw [sum_bij _ (enc.toBijection _)]; rfl

end Fintype

namespace Finite

public instance [fi: Finite ι] [fa: ∀i, Finite (α i)] : Finite (Σi, α i) := by
  induction fi with | _ ci fi =>
  have ⟨ca, f⟩ := Finite.choice (α := fun _ => ℕ) (P := fun i a => Nonempty (Bijection (Fin a) (α (fi i)))) ?_
  replace ⟨f⟩ := Finite.choose f
  exists ∑i, ca i
  exact (Equiv.finSigma ci (fun i => ca i)).toBijection
      |>.trans (Bijection.congr_sigma fi (fun i => (f _)))
  intro i
  obtain ⟨c, hc⟩ := fa (fi i)
  exists c
  exact ⟨hc⟩

end Finite
