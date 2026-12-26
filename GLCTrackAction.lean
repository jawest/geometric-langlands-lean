import GLCTrackExample
import GLCHigherPrism
import GLCOutgoingCells
import GLCSimplexStageDescent

/-! Precompose a whole right mapping space with an enriched edge. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T U P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Right SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

abbrev pre (U : Ch k) (a : A ⟶ T) := rightRestrict k U a

theorem pre_comp (U : Ch k) (a : A ⟶ B) (b : B ⟶ T) :
    pre U b ≫ pre U a = pre U (a ≫ b) := by
  unfold pre rightRestrict
  rw [assoc,assoc,Iso.inv_hom_id_assoc,← assoc (model.map _),← CategoryTheory.Functor.map_comp]
  rw [← FieldStages.Outgoing.restrict_comp]
  rfl

theorem pre_id (U A : Ch k) : pre U (𝟙 A) = 𝟙 _ := by
  unfold pre rightRestrict
  rw [FieldStages.Mapping.restrict_id]
  change _ ≫ model.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id,id_comp,Iso.hom_inv_id]

variable (U) (e : Path A T)

def slide : Space T U ⊗ I ⟶ Space A U :=
  (show Space T U ⊗ I ⟶ I ⊗ Space T U from
    { app := fun _ x => (x.2, x.1)
      naturality := fun _ _ _ => rfl }) ≫
    ((SSet.yonedaEquiv (X := Space A T)).symm e ▷ Space T U) ≫
      (mappingSSetEnrichment k).comp A T U

theorem slide_end (i : Fin 2) (a : A ⟶ T)
    (h : ((M A T).δ (1-i)).hom e = (vertexHomEquiv k A T).symm a) :
    endpoint _ i ≫ slide U e = underlyingMap (MappingFiber.restrict k U a) := by
  rw [← ConeTrack.precomposition]
  apply NatTrans.ext
  funext j x
  have u : (SSet.stdSimplex.const.{u} 1 i j).down =
      SimplexCategory.const j.unop ⦋0⦌ 0 ≫ SimplexCategory.δ (1-i) := by
    change (_ : j.unop ⟶ ⦋1⦌) = _
    ext l : 3
    fin_cases i <;> rfl
  have r : (Space A T).map (SSet.stdSimplex.const.{u} 1 i j).down.op e =
      (mappingUnitEquiv k A T a).app j PUnit.unit := by
    rw [u,op_comp,FunctorToTypes.map_comp_apply]
    change ((M A T).map (SimplexCategory.const j.unop ⦋0⦌ 0).op).hom
      (((M A T).δ (1-i)).hom e) = _
    rw [h]
    rfl
  exact congrArg (fun y => ((mappingSSetEnrichment k).comp A T U).app j (y,x)) r

def move : R T U ⊗ I ⟶ R A U :=
  ((rightIso k U T).hom ▷ I) ≫ Right.time _ ≫ model.map (slide U e) ≫ (rightIso k U A).inv

theorem move_end (i : Fin 2) (a : A ⟶ T)
    (h : ((M A T).δ (1-i)).hom e = (vertexHomEquiv k A T).symm a) :
    endpoint _ i ≫ move U e = pre U a := by
  unfold move pre rightRestrict
  rw [← assoc,show endpoint _ i ≫ ((rightIso k U T).hom ▷ I) =
    (rightIso k U T).hom ≫ endpoint _ i from rfl,assoc,← assoc (endpoint _ i),
    time_endpoint,← assoc (model.map _),← CategoryTheory.Functor.map_comp,slide_end U e i a h]

end GLCFoundations.FilteredField.CoherentThree
