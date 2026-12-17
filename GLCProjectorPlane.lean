import GLCProjectorDefect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}
namespace Example
open CochainComplex Preadditive
open SignedSpan.Rational (line)
open Idem.Rational (cube plane H V)

theorem cube_good : Good cube := by
  apply boundedFiniteFieldCohomology
  have off (i : ℤ) (h : i ≠ 0) : IsZero (cube.X i) :=
    isZero_single_obj_X _ 0 (V 3) i h
  refine ⟨fun i => ?_,0,0,fun i h => off i (by omega)⟩
  by_cases a : i = 0
  · subst i
    let e := (singleObjXSelf (ComplexShape.up ℤ) 0 (V 3)).toLinearEquiv
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  letI := PerfectNerve.small (off i a)
  infer_instance

theorem source_good : Good complex :=
  PerfectNerve.pair cube_good (PerfectNerve.cone _ PerfectNerve.Rational.perfect_line
    PerfectNerve.Rational.perfect_line)

theorem image_good : Good (piece opMap) := perfect squareHomotopy source_good

abbrev toPlane := backTo opMap ≫ π
abbrev ofPlane := ι ≫ onto opMap

def identifies : HomotopyEquiv (piece opMap) plane where
  hom := toPlane
  inv := ofPlane
  homotopyHomInvId := by
    have t := ((round opMap).trans erase).symm
    refine (Homotopy.ofEq (show toPlane ≫ ofPlane =
      (backTo opMap ≫ keep) ≫ onto opMap by simp only [toPlane,ofPlane,keep,assoc])).trans ?_
    refine ((t.compLeft (backTo opMap)).compRight (onto opMap)).trans (Homotopy.ofEq ?_)
    rw [← assoc (backTo opMap) (onto opMap),section_eq squareHomotopy,id_comp,
      section_eq squareHomotopy]
  homotopyInvHomId := by
    have t := (round opMap).trans erase
    refine (Homotopy.ofEq (show ofPlane ≫ toPlane =
      (ι ≫ onto opMap ≫ backTo opMap) ≫ π by simp only [toPlane,ofPlane,assoc])).trans ?_
    refine ((t.compLeft ι).compRight π).trans (Homotopy.ofEq ?_)
    rw [keep,← assoc ι π,retract,id_comp,retract]

abbrev coordinates := identifies.toHomologyIso 0 ≪≫ H 2

theorem rank : Module.finrank ℚ ((piece opMap).homology 0) = 2 := by
  rw [coordinates.toLinearEquiv.finrank_eq]
  exact (Module.finrank_pi (R := ℚ) (ι := Fin 2)).trans (Fintype.card_fin _)

end Example
end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
