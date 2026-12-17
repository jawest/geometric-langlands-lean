import GLCRepEdge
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

/-- Change the apex by the actual coherent edge over a quasi-isomorphism. -/
theorem transport {T : Ch k} (f : model X ⟶ T) (hf : QuasiIso f) :
    IsColimitVertex (strictStages X) (cone T X f).val := by
  have h : Cylinder.Witness (ambient k) ((proj X).app _ (lifted X f)) := by
    rw [lifted_projection]
    apply ConeRotation.nerve_witness k
    apply (Square.apex_quasiIso k _).mpr
    rw [arrow_edge]
    exact hf
  have hi := Cylinder.push_initial (proj X) (target_lifts _) (lifted X f) h
  rw [lifted_source,lifted_target] at hi
  exact hi (colimit X)

abbrev apex := cone X X (fieldCohomologyModelMap X)

/-- The whole coherent cocone, including the specified comparison legs. -/
theorem presentation :
    IsFiltered (Finset (vectors X)) ∧
    (∀ s, PerfectNerve.Good ((stages X).obj s)) ∧
    (proj X).app _ (apex X).val = point X ∧
    IsColimitVertex (strictStages X) (apex X).val :=
  ⟨(stage_data X).1,(stage_data X).2.1,target_proj _ _ _,
    transport X _ (fieldCohomologyModelMap_quasiIso X)⟩

theorem mixed (d : StringOf X m) {i : V.{u} m} {j : V.{u} 0} (a : (cross i j).obj t) :
    Right.move (labelL X X d i) (labelR X X d j)
      ((((apex X).val.cells.app (op ⦋m⦌) (ULift.up d)).map
        (pt (L 0 i)) (pt (R m j))).app t a) =
      (mappingUnitEquiv k _ X ((FieldStages.comparison X).ι.app (atStage X d i))).app t PUnit.unit :=
  cone_paths _ _ _ d a

end GLCFoundations.FieldStages.Weights.Presentation
