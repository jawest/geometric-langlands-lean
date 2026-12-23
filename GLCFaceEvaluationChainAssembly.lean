import GLCFaceTensorEvaluationRead
import GLCFaceEvaluationSupport
import Mathlib.CategoryTheory.Monoidal.Preadditive

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex
open scoped GLCFaceEvaluationTensor
namespace GLCFaceEvaluationChainAssembly
open GLCSimplexFaces GLCFaceEvaluationTensor GLCFaceTensorDifferential
open GLCFaceCoordinateEvaluation GLCFaceEvaluationSupport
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

theorem tensor_zero_left {U V : ModuleCat.{u} A} (h : IsZero U) : IsZero (U ⊗ V) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← id_whiskerRight, (IsZero.iff_id_eq_zero _).mp h,
    MonoidalPreadditive.zero_whiskerRight]

theorem tensor_zero_right {U V : ModuleCat.{u} A} (h : IsZero V) : IsZero (U ⊗ V) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  rw [← MonoidalCategory.whiskerLeft_id, (IsZero.iff_id_eq_zero _).mp h,
    MonoidalPreadditive.whiskerLeft_zero]

/-- To assemble a chain map it suffices to verify the supported summands.
Outside the respective half-lines the domain of the summand is zero. -/
def assemble (i : Faces)
    (compat : ∀ (n p : ℕ) (k : ℤ) (h : (n : ℤ)+ -(p : ℤ)=k),
      incl (K.total up) i n p k h ≫ evaluateDegree X K identify i k ≫
        (base (X.obj i)).d k (k+1) =
      incl (K.total up) i n p k h ≫ (middle (K.total up) i).d k (k+1) ≫
        evaluateDegree X K identify i (k+1)) :
    middle (K.total up) i ⟶ base (X.obj i) where
  f k := evaluateDegree X K identify i k
  comm' k j hj := by
    change k+1=j at hj
    subst j
    apply mapBifunctor.hom_ext
    intro r s h
    change r+s=k at h
    by_cases hr : 0≤r
    · by_cases hs : s≤0
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, r=(n : ℤ) :=
          ⟨r.toNat, (Int.toNat_of_nonneg hr).symm⟩
        obtain ⟨p, rfl⟩ : ∃ p : ℕ, s=-(p : ℤ) := by
          refine ⟨(-s).toNat, ?_⟩
          have := Int.toNat_of_nonneg (show 0 ≤ -s by omega)
          omega
        let e := MonoidalCategory.tensorIso (baseAt (K.total up) n) (faceAt (A := A) i p)
        apply (cancel_epi e.inv).mp
        simpa only [incl, Category.assoc] using compat n p k h
      · exact (tensor_zero_right (simplices_positive (A := A) i s (by omega))).eq_of_src _ _
    · exact (tensor_zero_left (base_negative (K.total up) r (by omega))).eq_of_src _ _

end
end GLCFaceEvaluationChainAssembly
