import GLCRepCriterion
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
open CategoryTheory.Category
open Mapping (maps Space total leg erasedColimit erased compareMap)
open ConeTrack (rightMaps rightIso)
variable (A : Ch k)

namespace Test
open FieldStages.Rational (U T strict_failure)
open SignedSpan.Rational (line value value_a)
abbrev W := line ⊞ T

theorem nonzero : ¬ Nonempty (Homotopy (𝟙 W) 0) := by
  rintro ⟨h⟩
  have s : Flat line := fun _ _ => rfl
  have e := rigid s s ((h.compLeft (biprod.inl : line ⟶ W)).compRight biprod.fst)
  rw [comp_id,biprod.inl_fst,comp_zero,zero_comp] at e
  have q : (1 : ℚ) = value 0 := value_a.symm.trans (congrArg value e)
  simp [value] at q

theorem not_strict : ¬ Nonempty (IsColimit (FieldStages.comparison W)) := by
  intro h
  have q := (strict_iff W).mp h
  apply strict_failure.2.1
  apply (strict_iff T).mpr
  intro i j
  let f : T ⟶ W := biprod.inr
  let g : W ⟶ T := biprod.snd
  have e : f.f j ≫ g.f j = 𝟙 _ :=
    congrArg (fun u : T ⟶ T => u.f j) (show f ≫ g = 𝟙 _ from biprod.inr_snd)
  rw [← comp_id (T.d i j),← e,← assoc,← f.comm,q,comp_zero,zero_comp]

theorem genuine :
    IsColimitVertex (strictStages W) (apex W).val ∧
    ¬ Nonempty (IsColimit (FieldStages.comparison W)) ∧
    ¬ Nonempty (Homotopy (𝟙 W) 0) ∧ Tests W ∧ ¬ Tests U :=
  ⟨(presentation W).2.2.2,not_strict,nonzero,
    (perfect_iff_tests W).mp (PerfectNerve.pair PerfectNerve.Rational.perfect_line strict_failure.1),
    fun h => PerfectNerve.Rational.unbounded.1 ((perfect_iff_tests U).mpr h)⟩

end Test

end GLCFoundations.FieldStages.Weights.Presentation
