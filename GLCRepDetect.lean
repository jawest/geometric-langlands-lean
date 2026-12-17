import GLCRepRight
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

open ConeTrack (fromRight intoRight intoRight_fromRight)
def readVertex {Y : Ch k} (z : (rightMaps k Y A) _⦋0⦌) : A ⟶ Y :=
  vertexHomEquiv k A Y ((fromRight k A Y).app _ z).down

theorem read_post {Y Z : Ch k} (f : Y ⟶ Z) (z : (rightMaps k Y A) _⦋0⦌) :
    readVertex A (((outgoing A).map f).app _ z) = readVertex A z ≫ f := by
  have h : (outgoing A).map f ≫ fromRight k A Z =
      fromRight k A Y ≫ SSet.uliftFunctor.map (send A f) :=
    ConeTrack.fromRight_natural k A Y (E := A) (U := Z) ((maps A).map f)
  let x := ((fromRight k A Y).app (op ⦋0⦌) z).down
  change vertexHomEquiv k A Z ((((outgoing A).map f ≫ fromRight k A Z).app _ z).down) = _
  rw [h]
  change vertexHomEquiv k A Z ((underlyingMap ((maps A).map f)).app (op ⦋0⦌) x) = _
  rw [Mapping.push_apply,composeSimplex_vertex,mappingUnitEquiv_vertex,LinearEquiv.apply_symm_apply]
  rfl

theorem read_path (p : (rightMaps k X A) _⦋1⦌) :
    Nonempty (Homotopy (readVertex A ((rightMaps k X A).δ 0 p))
      (readVertex A ((rightMaps k X A).δ 1 p))) := by
  letI := mappingSimplicialCategory (A := ModuleCat.{u} k) k
  refine ⟨Homotopy.symm ((homotopy_iff_mappingEdge k _ _).mpr ?_).some⟩
  refine ⟨((fromRight k A X).app _ p).down,?_,?_⟩ <;>
    rw [mappingSimplicialCategory_vertex,readVertex,LinearEquiv.symm_apply_apply]
  · exact congrArg ULift.down (congrFun ((fromRight k A X).naturality
      (SimplexCategory.δ 1).op) p).symm
  exact congrArg ULift.down (congrFun ((fromRight k A X).naturality
    (SimplexCategory.δ 0).op) p).symm

def identityPoint : (rightMaps k X X) _⦋0⦌ :=
  (intoRight k X X).app _ (ULift.up ((vertexHomEquiv k X X).symm (𝟙 X)))

theorem read_identity : readVertex X (identityPoint X) = 𝟙 X := by
  unfold readVertex identityPoint
  rw [ConeTrack.intoRight_apply]
  exact LinearEquiv.apply_symm_apply _ _

end GLCFoundations.FieldStages.Weights.Presentation
