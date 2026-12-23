import GLCFaceRecoverDiagram
import GLCFaceBoundedMiddle
import GLCFaceVertexCompare

/-! The actual signed and truncated middle recovers a strict descent
diagram presented by a functor on injective simplex maps. -/
open CategoryTheory CategoryTheory.Preadditive
open scoped BigOperators GLCFaceEvaluationTensor
namespace GLCFaceConcreteRecovery
open GLCSimplexFaces GLCAmitsurCohomologyRows GLCAmitsurEffectiveTotal
open GLCAmitsurTotalNaturality GLCFaceEvaluationRoute GLCFaceEvaluationNaturality
open GLCFaceVertexCompare GLCFaceStageLift GLCFaceRecoverDiagram
open GLCFaceEvaluationTensor
open GLCFirstQuadrantCoordinates
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

/-- An all-faces presentation of the underlying complex diagram. The
comparison is on the actual objects and cofaces, not just on homology. -/
structure FacesModel (D : Diagram A B) where
  X : Faces ⥤ Complex A
  identify (p : ℕ) : D.obj p ≅ X.obj (level p)
  face_comm (p : ℕ) (i : Fin (p+2)) :
    D.face p i ≫ (identify (p+1)).hom =
      (identify p).hom ≫ X.map (GLCSimplexFaces.face p i)

variable {D : Diagram A B} (S : FacesModel D)

def fits : Fits S.X (bicomplex D) where
  identify := S.identify
  horizontal p := by
    change (CochainComplex.of D.obj (differential D) (differential_square D)).d p (p+1) ≫
      (S.identify (p+1)).hom = _
    rw [CochainComplex.of_d, differential, sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    rw [Linear.smul_comp, S.face_comm, ← Int.cast_smul_eq_zsmul A, Int.cast_pow,
      Int.cast_neg, Int.cast_one]

theorem face_comm_inv (p : ℕ) (i : Fin (p+2)) :
    S.X.map (GLCSimplexFaces.face p i) ≫ (S.identify (p+1)).inv =
      (S.identify p).inv ≫ D.face p i := by
  apply (cancel_mono (S.identify (p+1)).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    S.face_comm, Iso.inv_hom_id_assoc]

abbrev evaluation : GLCFaceBoundedMiddle.boundedFamily A (total D) ⟶ S.X :=
  GLCFaceBoundedMiddle.boundedEvaluation A
    (evaluationNatTrans S.X (bicomplex D) (fits S))

def coefficientCone : CoefficientCone (GLCFaceBoundedMiddle.boundedFamily A (total D)) D where
  app p := (evaluation S).app (level p) ≫ (S.identify p).inv
  natural p i := by
    rw [← Category.assoc, (evaluation S).naturality, Category.assoc, face_comm_inv, Category.assoc]

theorem coefficient_vertex :
    (coefficientCone S).app 0 =
      GLCFaceBoundedMiddle.boundedAugment A (total D) (level 0) ≫
        edge (bicomplex D) := by
  have hv := evaluation_vertex S.X (bicomplex D) (fits S)
  have h := GLCFaceBoundedMiddle.boundedEvaluation_factors A
    (evaluationNatTrans S.X (bicomplex D) (fits S)) (level 0)
    (vertexEdge S.X (bicomplex D) (fits S)) hv
  change (evaluation S).app (level 0) ≫ (S.identify 0).inv = _
  change (evaluation S).app (level 0) = _ at h
  rw [h, vertexEdge]
  change (_ ≫ edge (bicomplex D) ≫ (S.identify 0).hom) ≫ (S.identify 0).inv = _
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- An actual zigzag of strict stage-linear diagrams with pointwise
quasi-isomorphisms. Naturality in the input strict diagram and comparison
with a homotopy-coherent limit are separate questions. -/
def concreteRecovery [Module.FaithfullyFlat A B] (hD : Cartesian D) : Recovery D :=
  recovery D hD (GLCFaceBoundedMiddle.augmentation A (total D))
    (GLCFaceBoundedMiddle.boundedAugment_quasiIso A (total D)) (coefficientCone S)
    (coefficient_vertex S)

end
end GLCFaceConcreteRecovery
