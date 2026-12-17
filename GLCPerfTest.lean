import GLCPerfObjects
import GLCPerfReplete
import GLCSignedSpanTest
import GLCSignedCospanTest

/-! # Two nonzero rational legs and both ordered tracks inside the perfect nerve -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
namespace GLCFoundations.PerfectNerve.Rational
open CoherentNerve Square
open SignedSpan.Rational (line a b)

theorem perfect_line : Good line := by
  apply boundedFiniteFieldCohomology
  have off (i : ℤ) (h : i ≠ 0) : IsZero (line.X i) :=
    isZero_single_obj_X _ 0 (ModuleCat.of ℚ ℚ) i h
  refine ⟨fun i => ?_,0,0,fun i h => off i (by omega)⟩
  by_cases e : i = 0
  · subst i
    exact FiniteDimensional.of_injective
      (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).toLinearEquiv.toLinearMap
      (singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)).toLinearEquiv.injective
  letI := small (off i e)
  infer_instance

open SignedSpan.Rational in
theorem span_test :
    ∃ R : Diagram (nerve ℚ), Square.IsPushout R ∧ Square.IsPullback R ∧
      lo (R ≫ inclusion ℚ) = SignedSpan.triL ℚ a b ∧
      hi (R ≫ inclusion ℚ) = SignedSpan.triR ℚ a b ∧
      value (d ≫ biprod.fst) = 1 ∧ value (d ≫ biprod.snd) = -2 ∧
      coeff lowerPath = 1 ∧ coeff upperPath = 0 := by
  obtain ⟨R,e⟩ := lift_span a b perfect_line perfect_line perfect_line
  have t := (pushout_iff R).mpr (e.symm ▸ SignedSpan.pushout ℚ a b)
  refine ⟨R,t,(bicartesian R).mp t,?_⟩
  rw [e]
  exact ⟨(SignedSpan.reference_faces ℚ a b).1,(SignedSpan.reference_faces ℚ a b).2,
    signs.1,signs.2,paths⟩

open SignedCospan.Rational (value d coeff lowerPath upperPath signs paths) in
theorem cospan_test :
    ∃ R : Diagram (nerve ℚ), Square.IsPullback R ∧ Square.IsPushout R ∧
      lo (R ≫ inclusion ℚ) = SignedCospan.triL ℚ a b ∧
      hi (R ≫ inclusion ℚ) = SignedCospan.triR ℚ a b ∧
      value (biprod.inl ≫ d) = 1 ∧ value (biprod.inr ≫ d) = -2 ∧
      coeff lowerPath = -1 ∧ coeff upperPath = 0 := by
  obtain ⟨R,e⟩ := lift_cospan a b perfect_line perfect_line perfect_line
  have t := (pullback_iff R).mpr (e.symm ▸ SignedCospan.pullback ℚ a b)
  refine ⟨R,t,(bicartesian R).mpr t,?_⟩
  rw [e]
  exact ⟨(SignedCospan.reference_faces ℚ a b).1,(SignedCospan.reference_faces ℚ a b).2,
    signs.1,signs.2,paths⟩

end GLCFoundations.PerfectNerve.Rational
