import GLCFaceCoordinateEvaluation

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped TensorProduct
namespace GLCFaceEvaluationVertexOnly
open GLCSimplexFaces GLCFaceCoordinateEvaluation GLCFirstQuadrantCoordinates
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

/-- A pure column-zero input evaluates to zero on positive-dimensional
simplex generators. This is the vanishing needed for the unit triangle. -/
theorem positive_vanish (p q n : ℕ) (h : p+q=n) (hp : p≠0) (i : Faces)
    (α : level p ⟶ i) (a : A) (x : (K.X 0).X n) :
    evaluateCoordinate X K identify p q n h i
      (K.ιTotal up 0 n n (Nat.zero_add n) x ⊗ₜ[A] Finsupp.single α a) = 0 := by
  rw [evaluateCoordinate_single]
  have hz := ι_project_other K 0 n p q n (Nat.zero_add n) h (Ne.symm hp)
  have hz' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hz) x
  change project K p q n h (K.ιTotal up 0 n n (Nat.zero_add n) x) = 0 at hz'
  rw [hz']
  simp

/-- A pure column-zero input evaluates on a vertex by its actual diagram map. -/
theorem vertex_read (n : ℕ) (i : Faces) (α : level 0 ⟶ i) (a : A) (x : (K.X 0).X n) :
    evaluateCoordinate X K identify 0 n n (Nat.zero_add n) i
      (K.ιTotal up 0 n n (Nat.zero_add n) x ⊗ₜ[A] Finsupp.single α a) =
        a • (X.map α).f n ((identify 0).hom.f n x) := by
  rw [evaluateCoordinate_single]
  have hx : project K 0 n n (Nat.zero_add n)
      (K.ιTotal up 0 n n (Nat.zero_add n) x) = x :=
    GLCAmitsurAugmentation.apply_comp_id (ι_project K 0 n n (Nat.zero_add n)) _
  rw [hx]
  exact one_zsmul _

end
end GLCFaceEvaluationVertexOnly
