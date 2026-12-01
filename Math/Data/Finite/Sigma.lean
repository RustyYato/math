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

public instance [fi: Fintype ι] [fa: ∀i, Fintype (α i)] : Fintype (Σi, α i) where
  card := ∑i, card (α i)
  toPre :=
    fi.toPre.recOnSubsingleton
    fun ri => choose_squash (fun i: Fin fi.card => (fa (ri.toBijection i)).toPre) |>.lift
    fun ra =>
      let fi := FiniteEncodable.mk _ ri
      let fa (i) := FiniteEncodable.mk _ (ra i)
      let f: FiniteEncodable (Σi: Fin _, (α (ri.toBijection i))) := inferInstance
      Squash.mk <| match f.toPre, hri:ri, f with
        | .hasInv e, .hasInv ri, f => .hasInv ((Equiv.fin_cast (by
            subst hri
            rw [sum_bij (bij := ri.toBijection)]
            rfl)).trans (Equiv.trans e (Equiv.congr_sigma ri <| fun i =>
            hri ▸ Equiv.id _)))
        | _, _, _ =>
          let e := f.toPre.toBijection
          .noInv ((Equiv.fin_cast (by
            subst hri
            rw [sum_bij (bij := ri.toBijection)]
            rfl)).toBijection.trans (Bijection.trans e (Bijection.congr_sigma ri.toBijection <| fun i =>
            hri ▸ Bijection.id _)))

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
