import GLCProjectorPlane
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

abbrev readPlane : V 3 ⟶ V 2 :=
  (H 3).inv ≫ homologyMap ((biprod.inl : cube ⟶ complex) ≫ onto opMap) 0 ≫ coordinates.hom

theorem readPlane_eq : readPlane = Idem.Rational.take := by
  have t : Homotopy ((biprod.inl : cube ⟶ complex) ≫ onto opMap ≫ backTo opMap ≫ π)
      Idem.Rational.split.π := by
    rw [← assoc (onto opMap)]
    refine ((((round opMap).trans erase).compRight π).compLeft biprod.inl).trans (Homotopy.ofEq ?_)
    rw [keep,assoc π,retract,comp_id,π,biprod.inl_fst_assoc]
  change (H 3).inv ≫ homologyMap _ 0 ≫ homologyMap toPlane 0 ≫ (H 2).hom = _
  rw [← assoc (homologyMap _ _),← homologyMap_comp,assoc biprod.inl,toPlane,
    t.homologyMap_eq]
  have e : homologyMap Idem.Rational.split.π 0 ≫ (H 2).hom =
      (H 3).hom ≫ Idem.Rational.take := singleObjHomologySelfIso_hom_naturality _ _ _
  rw [e,Iso.inv_hom_id_assoc]

theorem read_coordinates (x : Fin 3 → ℚ) : readPlane.hom x = ![x 0,x 1] := by
  rw [readPlane_eq]
  funext i
  fin_cases i <;> rfl

theorem regression :
    Good complex ∧ ¬ IsZero disk ∧ measure opMap = 2 ∧ measure (opMap ≫ opMap) = 4 ∧
    opMap ≫ opMap ≠ opMap ∧ Nonempty (Homotopy (opMap ≫ opMap) opMap) ∧
    (onModel opMap ≫ onModel opMap = onModel opMap) ∧
    Good (piece opMap) ∧ Module.finrank ℚ ((piece opMap).homology 0) = 2 ∧
    (∀ x : Fin 3 → ℚ, readPlane.hom x = ![x 0,x 1]) ∧
    Assembly.HasColimit (strictDiagram source_good squareHomotopy) :=
  ⟨source_good,disk_nonzero,double,quadruple,not_strict,⟨squareHomotopy⟩,
    strict_square squareHomotopy,image_good,rank,read_coordinates,walking_colimit _⟩

end Example
end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
