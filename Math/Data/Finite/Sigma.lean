module

public import Math.Data.Finite.Choice
public import Math.Data.Equiv.Fin.Sigma
public import Math.Data.Equiv.Basic
public import Math.Data.Finite.Dependent

namespace Math

variable {ι: Type*} {α: ι -> Type*}

namespace Fintype

variable [fi: Fintype ι] [fa: ∀i, Fintype (α i)]

public def sigma : Squash (FiniteEncoder (Σi, α i) (∑i, card (α i))) :=
    fi.toPre.recOnSubsingleton fun fi =>
    (choose_squash (fun i => (fa (fi.toBijection i)).toPre))
      |>.recOnSubsingleton fun fa =>
      Squash.mk <|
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
                rfl) <| (fa i).toEquiv' (hinv.right _)))
        else
          .noInv bij
      | .has_ne => .noInv bij

public instance [fi: Fintype ι] [fa: ∀i, Fintype (α i)] : Fintype (Σi, α i) where
  card := ∑i, card (α i)
  toPre := sigma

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
