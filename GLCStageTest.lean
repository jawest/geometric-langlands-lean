import GLCStageDetect

/-! # Unbounded rational examples on both sides of the strictness criterion -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.FieldStages
open scoped Classical
open PerfectNerve.Rational CochainComplex HomologicalComplex
namespace Rational

abbrev U := allDegrees
abbrev T := mappingCone (𝟙 U)

theorem unbounded_union :
    Nonempty (IsColimit (comparison U)) ∧
    (∀ s, PerfectNerve.Good ((stages U).obj s)) ∧
    ¬ ∃ s, ∃ g : U ⟶ (stages U).obj s, Nonempty (Homotopy (g ≫ (comparison U).ι.app s) (𝟙 U)) :=
  ⟨(strict_iff U).mpr (fun _ _ => rfl),(stage_data U).2.1,
    fun h => unbounded.1 ((perfect_iff_retract U).mpr h)⟩

/-- The actual coordinate 1 is hit in every degree, including negative degrees. -/
theorem one (n : ℤ) :
    ∃ s, ∃ y : ((stages U).obj s).X n,
      (((comparison U).ι.app s).f n).hom y = (1 : ℚ) := by
  letI := filtered (vectors U)
  have e := isColimitOfPreserves (eval (ModuleCat ℚ) (ComplexShape.up ℤ) n)
    unbounded_union.1.some
  exact Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (ModuleCat ℚ)) e) (1 : ℚ)

theorem strict_failure :
    PerfectNerve.Good T ∧ ¬ Nonempty (IsColimit (comparison T)) ∧
    Nonempty (IsColimit ((HomotopyCategory.quotient (ModuleCat ℚ) (ComplexShape.up ℤ)).mapCocone
      (comparison T))) := by
  refine ⟨unbounded.2.1,fun h => ?_,⟨quotientColimit T⟩⟩
  have t := (strict_iff T).mp h
  have z := rigid t t (fieldAcyclicContraction T
    ((quasiIso_iff_mappingCone_acyclic (𝟙 U)).mp inferInstance))
  apply unbounded.2.2 0
  exact (IsZero.iff_id_eq_zero _).mpr (congrArg (fun f : T ⟶ T => f.f 0) z)

end Rational
end GLCFoundations.FieldStages
