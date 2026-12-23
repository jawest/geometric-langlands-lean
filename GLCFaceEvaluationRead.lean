import GLCFaceCoordinateEvaluation

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped GLCFaceEvaluationTensor
namespace GLCFaceEvaluationRead
open GLCSimplexFaces GLCFaceCoordinateEvaluation
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
variable (identify : ∀ p, K.X p ≅ X.obj (level p))

theorem allSummands_onNat (i : Faces) (p q n : ℕ) (h : p+q=n) :
    allSummands X K identify i (n : ℤ) (-(p : ℤ)) (q : ℤ) (by omega) =
      integerSummand X K identify p q n h i := by
  unfold allSummands
  cases p
  all_goals simp only [Int.natCast_nonneg, neg_nonpos.mpr, dif_pos, neg_neg, Int.toNat_natCast]
  all_goals rfl

theorem evaluateDegree_onNat (i : Faces) (p q n : ℕ) (h : p+q=n) :
    HomologicalComplex.ιTensorObj (GLCFaceEvaluationTensor.base (K.total up))
      (GLCFaceEvaluationTensor.simplices (A := A) i) (n : ℤ) (-(p : ℤ)) (q : ℤ)
        (by omega) ≫ evaluateDegree X K identify i (q : ℤ) =
      integerSummand X K identify p q n h i := by
  rw [evaluateDegree_read, allSummands_onNat X K identify i p q n h]

theorem evaluateDegree_negative (i : Faces) (k : ℤ) (h : k<0) :
    evaluateDegree X K identify i k = 0 := by
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro r s hrs
  change HomologicalComplex.ιTensorObj (GLCFaceEvaluationTensor.base (K.total up))
    (GLCFaceEvaluationTensor.simplices (A := A) i) r s k hrs ≫
      evaluateDegree X K identify i k = _
  rw [evaluateDegree_read, Limits.comp_zero, allSummands_negative X K identify i r s k hrs h]

end
end GLCFaceEvaluationRead
