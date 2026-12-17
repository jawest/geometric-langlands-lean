import GLCProjectiveAugmentAcyclic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Abelian.Refinements

/-! Total of two augmented rows. Order the middle term as (overlap functions, chart forms). -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Augmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open scoped ZeroObject
open Preadditive
variable {C : Type*} [Category C] [Abelian C]

variable {R S : ShortComplex C} (r : R ⟶ S)
def input : ShortComplex C :=
  ShortComplex.mk r.τ₁ (0 : S.X₁ ⟶ 0) Limits.comp_zero

def total : ShortComplex C :=
  ShortComplex.mk (biprod.lift R.g r.τ₂) (biprod.snd ≫ S.g - biprod.fst ≫ r.τ₃)
    (by simp [comp_sub, r.comm₂₃])

def includeRows : input r ⟶ total r where
  τ₁ := R.f
  τ₂ := S.f ≫ biprod.inr
  τ₃ := 0
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [input, total, r.comm₁₂]
  comm₂₃ := by simp [total, comp_sub]

def onto : total r ⟶ quotient r.τ₃ where
  τ₁ := R.g
  τ₂ := biprod.map (𝟙 _) S.g
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply biprod.hom_ext <;> simp [total, quotient, r.comm₂₃]
  comm₂₃ := by simp [total, quotient, comp_sub]

def resolution : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk (chain (includeRows r)) (chain (onto r)) (by
    ext i
    change component (includeRows r) i ≫ component (onto r) i = 0
    match i with
    | .ofNat 0 => exact R.zero
    | .ofNat 1 =>
      change (S.f ≫ biprod.inr) ≫ biprod.map (𝟙 R.X₃) S.g = 0
      simp
    | .ofNat 2 => exact Limits.zero_comp
    | .ofNat (_+3) => exact Limits.zero_comp
    | .negSucc _ => exact Limits.zero_comp)

theorem with_extra (A : C) (h : S.ShortExact) :
    (ShortComplex.mk (S.f ≫ biprod.inr) (biprod.map (𝟙 A) S.g) (by simp)).ShortExact := by
  haveI := h.mono_f
  haveI := h.epi_g
  refine ShortComplex.ShortExact.mk' ?_ (by dsimp; infer_instance) (by dsimp; infer_instance)
  rw [ShortComplex.exact_iff_exact_up_to_refinements]
  intro B x hx
  change x ≫ biprod.map (𝟙 A) S.g = 0 at hx
  have h₁ : x ≫ biprod.fst = 0 := by simpa using hx =≫ biprod.fst
  have h₂ : (x ≫ biprod.snd) ≫ S.g = 0 := by simpa using hx =≫ biprod.snd
  refine ⟨B, 𝟙 B, inferInstance, h.exact.lift _ h₂, ?_⟩
  apply biprod.hom_ext <;> simp [h₁]

private theorem trivial (A : C) :
    (ShortComplex.mk (0 : 0 ⟶ A) (𝟙 A) (by simp)).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ (by dsimp; infer_instance)
  · apply (ShortComplex.exact_iff_mono _ (by rfl)).mpr
    change Mono (𝟙 A)
    infer_instance
  · exact (isZero_zero C).mono _

theorem exact_resolution (h : R.ShortExact) (e : S.ShortExact) : (resolution r).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  match i with
  | .ofNat 0 => exact h
  | .ofNat 1 => exact with_extra R.X₃ e
  | .ofNat 2 => exact trivial S.X₃
  | .ofNat (_+3) | .negSucc _ =>
    refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ _ (isZero_zero C))
      ((isZero_zero C).mono _) ((isZero_zero C).epi _)

theorem quasi (h : R.ShortExact) (e : S.ShortExact) : QuasiIso (chain (includeRows r)) :=
  acyclic_quotient (exact_resolution r h e) (quotient_acyclic r.τ₃)

end
end GLC1.ProjectiveLine.Cartier.Augmentation
