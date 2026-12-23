import GLCFaceEvaluationRoute
import GLCEvaluationCancellation

open CategoryTheory
open scoped TensorProduct BigOperators
namespace GLCFaceEvaluationLocalChain
open GLCSimplexFaces GLCFaceEvaluationRoute GLCFaceCoordinateEvaluation GLCFirstQuadrantCoordinates
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable (X : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ)
variable (K : HomologicalComplex₂ (ModuleCat.{u} A) up up)
variable (S : Fits X K)

theorem interior_on_one (p q n : ℕ) (h : p+q+1=n) {i : Faces} (α : level (p+1) ⟶ i)
    (t : (K.total up).X n) :
    evaluateCoordinate X K S.identify (p+1) (q+1) (n+1) (by omega) i
      ((K.total up).d n (n+1) t ⊗ₜ[A] Finsupp.single α (1 : A)) +
      (-1 : ℤ)^n • (∑ j : Fin (p+2), (-1 : ℤ)^j.val •
        evaluateCoordinate X K S.identify p (q+1) n (by omega) i
          (t ⊗ₜ[A] Finsupp.single (face p j ≫ α) (1 : A))) =
      (X.obj i).d q (q+1)
        (evaluateCoordinate X K S.identify (p+1) q n (by omega) i
          (t ⊗ₜ[A] Finsupp.single α (1 : A))) := by
  simp only [evaluateCoordinate_single, one_smul,
    interior_project_value K p q n h t]
  simp only [map_add, map_zsmul, horizontal_apply X K S p (q+1) α]
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (vertical_then_face X K S (p+1) q α)) (project K (p+1) q n (by omega) t)
  change (X.map α).f (q+1) ((S.identify (p+1)).hom.f (q+1)
      ((K.X (p+1)).d q (q+1) (project K (p+1) q n (by omega) t))) =
    (X.obj i).d q (q+1)
      ((X.map α).f q ((S.identify (p+1)).hom.f q (project K (p+1) q n (by omega) t))) at he
  rw [he]
  simp only [smul_comm ((-1 : ℤ)^_) (GLCEvaluationSign.sign n p), ← Finset.smul_sum]
  simpa only [smul_comm ((-1 : ℤ)^n) (GLCEvaluationSign.sign n p)] using
    (GLCEvaluationCancellation.interior (M := (X.obj i).X (q+1)) n p _ _)

theorem bottom_on_one (n : ℕ) {i : Faces} (α : level (n+1) ⟶ i)
    (t : (K.total up).X n) :
    evaluateCoordinate X K S.identify (n+1) 0 (n+1) (by omega) i
      ((K.total up).d n (n+1) t ⊗ₜ[A] Finsupp.single α (1 : A)) +
      (-1 : ℤ)^n • (∑ j : Fin (n+2), (-1 : ℤ)^j.val •
        evaluateCoordinate X K S.identify n 0 n (by omega) i
          (t ⊗ₜ[A] Finsupp.single (face n j ≫ α) (1 : A))) = 0 := by
  simp only [evaluateCoordinate_single, one_smul, bottom_project_value K n t,
    horizontal_apply X K S n 0 α]
  simp only [smul_comm ((-1 : ℤ)^_) (GLCEvaluationSign.sign n n), ← Finset.smul_sum]
  simpa only [smul_comm ((-1 : ℤ)^n) (GLCEvaluationSign.sign n n)] using
    (GLCEvaluationCancellation.bottom (M := (X.obj i).X 0) n n _)

theorem vertex_on_one (n : ℕ) {i : Faces} (α : level 0 ⟶ i)
    (t : (K.total up).X n) :
    evaluateCoordinate X K S.identify 0 (n+1) (n+1) (Nat.zero_add _) i
      ((K.total up).d n (n+1) t ⊗ₜ[A] Finsupp.single α (1 : A)) =
      (X.obj i).d n (n+1)
        (evaluateCoordinate X K S.identify 0 n n (Nat.zero_add _) i
          (t ⊗ₜ[A] Finsupp.single α (1 : A))) := by
  simp only [evaluateCoordinate_single, one_smul, GLCEvaluationSign.sign, one_zsmul,
    vertex_project_value K n t]
  exact DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (vertical_then_face X K S 0 n α))
    (project K 0 n n (Nat.zero_add _) t)

end
end GLCFaceEvaluationLocalChain
