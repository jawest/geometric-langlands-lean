import GLCFaceTensorDifferential
import GLCFaceEvaluationRead

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceTensorEvaluationRead
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceTensorDifferential
open GLCFaceCoordinateEvaluation GLCFaceEvaluationRead
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
variable {A : Type u} [CommRing A]
local notation "up" => ComplexShape.up ℕ
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
variable (identify : ∀ p, K.X p ≅ X.obj (level p))

theorem evaluate_incl (i : Faces) (n p q : ℕ) (h : p+q=n) :
    incl (K.total up) i n p (q : ℤ) (by omega) ≫ evaluateDegree X K identify i (q : ℤ) =
      evaluateCoordinate X K identify p q n h i ≫ (baseAt (X.obj i) q).inv := by
  rw [incl, Category.assoc, evaluateDegree_onNat X K identify i p q n h]
  change _ ≫ (MonoidalCategory.tensorHom (baseAt (K.total up) n).hom
    (faceAt (A := A) i p).hom ≫ _) = _
  simp only [← tensor_comp_assoc, Iso.inv_hom_id, tensor_id, Category.id_comp]
  rfl

theorem evaluate_incl_negative (i : Faces) (n p : ℕ) (k : ℤ)
    (h : (n : ℤ) + -(p : ℤ) = k) (hk : k<0) :
    incl (K.total up) i n p k h ≫ evaluateDegree X K identify i k = 0 := by
  rw [evaluateDegree_negative X K identify i k hk, comp_zero]

end
end GLCFaceTensorEvaluationRead
