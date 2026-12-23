import GLCFaceEvaluationNaturality
import GLCFirstQuadrantProjectionNaturality

/-! Compatibility of signed evaluation with changing the input bicomplex
and its faces-only presentation. -/
open CategoryTheory CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor TensorProduct
namespace GLCFaceInputNaturality
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceResolution GLCFaceRepresentable
open GLCFaceEvaluationRoute GLCFaceCoordinateEvaluation GLCFaceGeneratorCalculus
open GLCFirstQuadrantCoordinates GLCFirstQuadrantProjectionNaturality
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
attribute [local instance] GLCAmitsurTotal.upNatSigns
local notation "up" => ComplexShape.up ℕ
variable {A : Type u} [CommRing A]
variable {X Y : Faces ⥤ CochainComplex (ModuleCat.{u} A) ℕ}
variable {K L : HomologicalComplex₂ (ModuleCat.{u} A) up up}
variable (S : Fits X K) (R : Fits Y L) (f : K ⟶ L) (η : X ⟶ Y)
variable (hη : ∀ p : ℕ, f.f p ≫ (R.identify p).hom =
  (S.identify p).hom ≫ η.app (level p))
local notation "F" => HomologicalComplex₂.total.map f up

include hη in
theorem coord_input (p q n : ℕ) (h : p+q=n) (i : Faces) :
    ((F).f n ▷ free A (level p) i) ≫ evaluateCoordinate Y L R.identify p q n h i =
      evaluateCoordinate X K S.identify p q n h i ≫ (η.app i).f q := by
  refine ext_on_generator (A := A) (P := (show Type from level p ⟶ i))
    (U := (K.total up).X n) (V := (Y.obj i).X q) _ _ ?_
  intro t α
  change evaluateCoordinate Y L R.identify p q n h i
    (((F).f n ▷ free A (level p) i) (t ⊗ₜ[A] Finsupp.single α (1 : A))) =
    (η.app i).f q (evaluateCoordinate X K S.identify p q n h i
      (t ⊗ₜ[A] Finsupp.single α (1 : A)))
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply, evaluateCoordinate_single,
    evaluateCoordinate_single, one_smul, one_smul]
  have hp := DFunLike.congr_fun
    (congrArg ModuleCat.Hom.hom (project_natural f p q n h)) t
  change project L p q n h ((F).f n t) = (f.f p).f q (project K p q n h t) at hp
  have hc := congrArg (fun g : K.X p ⟶ Y.obj (level p) => g.f q) (hη p)
  have hn := congrArg (fun g : X.obj (level p) ⟶ Y.obj i => g.f q) (η.naturality α)
  simp only [HomologicalComplex.comp_f] at hc hn
  rw [hp, show (R.identify p).hom.f q ((f.f p).f q (project K p q n h t)) =
      (η.app (level p)).f q ((S.identify p).hom.f q (project K p q n h t)) from
        DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hc) _]
  rw [show (η.app i).f q (GLCEvaluationSign.sign n p •
      (X.map α).f q ((S.identify p).hom.f q (project K p q n h t))) =
      GLCEvaluationSign.sign n p •
        (η.app i).f q ((X.map α).f q ((S.identify p).hom.f q (project K p q n h t))) from
          map_zsmul ((η.app i).f q).hom _ _]
  exact congrArg (GLCEvaluationSign.sign n p • ·)
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hn.symm) _)

end
end GLCFaceInputNaturality
