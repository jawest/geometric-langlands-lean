import GLCRepUnion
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

variable (e : (mappingModule k X X) _⦋1⦌)

def targetCylinder : Space A X ⊗ I ⟶ Space A X :=
  (Space A X ◁ (SSet.yonedaEquiv (X := Space X X)).symm e) ≫
    (mappingSSetEnrichment k).comp A X X

theorem target_endpoint (i : Fin 2) (f : X ⟶ X)
    (h : ((mappingModule k X X).δ (1-i)).hom e = (vertexHomEquiv k X X).symm f) :
    endpoint (Space A X) i ≫ targetCylinder X A e = send A f := by
  change _ = underlyingMap ((maps A).map f)
  rw [Mapping.maps_push,← FiberCone.postcomposition]
  apply NatTrans.ext
  funext j x
  have u : (SSet.stdSimplex.const.{u} 1 i j).down =
      SimplexCategory.const j.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1-i) := by
    change (_ : j.unop ⟶ ⦋1⦌) = _
    ext l : 3
    fin_cases i <;> rfl
  have r : (Space X X).map (SSet.stdSimplex.const.{u} 1 i j).down.op e =
      (mappingUnitEquiv k X X f).app j PUnit.unit := by
    rw [u,op_comp,FunctorToTypes.map_comp_apply]
    change ((mappingModule k X X).map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom
      (((mappingModule k X X).δ (1-i)).hom e) = _
    rw [h]
    rfl
  exact congrArg (fun y => ((mappingSSetEnrichment k).comp A X X).app j (x,y)) r


theorem target_transport :
    ∃ H : Space A X ⊗ I ⟶ Space A X, endpoint _ 0 ≫ H = 𝟙 _ ∧
      endpoint _ 1 ≫ H = send A (fieldCohomologyModelProjection X) ≫
        send A (fieldCohomologyModelMap X) := by
  letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
  obtain ⟨z,h,g⟩ := (homotopy_iff_mappingEdge k (𝟙 X) (Mapping.project X)).mp
    ⟨fieldCohomologyModelHomotopy X⟩
  rw [mappingSimplicialCategory_vertex] at h g
  refine ⟨targetCylinder X A z,?_,?_⟩
  · rw [target_endpoint X A z 0 (𝟙 X) h]
    exact ((maps A) ⋙ forgetToSSet k).map_id X
  rw [target_endpoint X A z 1 (Mapping.project X) g]
  exact ((maps A) ⋙ forgetToSSet k).map_comp _ _

end GLCFoundations.FieldStages.Weights.Presentation
