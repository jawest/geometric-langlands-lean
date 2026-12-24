import GLCCurveIntrinsicCurvature
import GLCCurveDescentEquivalence
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Integrable connections on a finite principal cover

Flatness is checked on the actual restrictions, detected on the cover, and
preserved under horizontal frame isomorphisms. Both functors and both
comparison isomorphisms are restrictions of the ordinary equivalence.
-/

open TensorProduct CategoryTheory KaehlerDifferential GLCCurveExterior
open GLCCurveDescent GLCCurveConnectionGlue
namespace GLCCurveFlat
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
local notation "V" => (⋀[A]^2 (Ω[A⁄k]))
section Local
variable (B : Type u) [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  (X : Global k A)
local notation "U" => (⋀[B]^2 (Ω[B⁄k]))
local notation "δ" => KaehlerDifferential.map k k A B
local notation "cancel₁" => AlgebraTensorModule.cancelBaseChange A B B (Ω[B⁄k]) X.M
local notation "cancel₂" => AlgebraTensorModule.cancelBaseChange A B B U X.M

def twoForms : (V ⊗[A] X.M) →ₗ[A] (U ⊗[A] X.M) :=
  AlgebraTensorModule.rTensor A X.M (mapTwo k k A B)

theorem left_restrict (ω : Ω[A⁄k]) (t : Ω[A⁄k] ⊗[A] X.M) :
    cancel₂ (left (δ ω) ((cancel₁).symm (forms k A X.M B t))) =
      twoForms B X (left ω t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul η m =>
    rw [forms, AlgebraTensorModule.rTensor_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      left_tmul, AlgebraTensorModule.cancelBaseChange_tmul, one_smul, left_tmul, twoForms,
      AlgebraTensorModule.rTensor_tmul, mapTwo_wedge]

theorem restrict_curvature (m : X.M) :
    cancel₂ (curvature (localOp B X) (localRule B X) (1 ⊗ₜ[A] m)) =
      twoForms B X (curvature X.op X.rule m) := by
  change cancel₂ (nextD (localOp B X) (localRule B X) (localOp B X (1 ⊗ₜ[A] m))) =
    twoForms B X (nextD X.op X.rule (X.op m))
  rw [localOp_one]
  generalize X.op m = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul ω x =>
    rw [forms, AlgebraTensorModule.rTensor_tmul, AlgebraTensorModule.cancelBaseChange_symm_tmul,
      extend_tmul, localOp_one, map_sub, AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      left_restrict, extend_tmul, map_sub]
    congr 1
    rw [twoForms, AlgebraTensorModule.rTensor_tmul, map_dOne]

theorem flat_local (h : Flat X.op X.rule) : Flat (localOp B X) (localRule B X) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact map_zero _
  | add x y hx hy => rw [map_add, hx, hy, add_zero]
  | tmul b m =>
    have he : b ⊗ₜ[A] m = b • ((1 : B) ⊗ₜ[A] m) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    apply (cancel₂).injective
    rw [he, map_smul, map_smul, restrict_curvature, h, map_zero, smul_zero, map_zero]

theorem detect_tensor (S : Submonoid A) [IsLocalization S B]
    (z : V ⊗[A] X.M) (h : twoForms B X z = 0) : (1 : B) ⊗ₜ[A] z = 0 := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) S
  let f := (TensorProduct.assoc A B V X.M).toLinearMap.comp
    (((readBack k A B S).restrictScalars A).rTensor X.M)
  have H : f (twoForms B X z) = (1 : B) ⊗ₜ[A] z := by
    clear h
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, tmul_add]
    | tmul ω x =>
      change TensorProduct.assoc A B V X.M
        (readBack k A B S (mapTwo k k A B ω) ⊗ₜ[A] x) = _
      rw [readBack_map, TensorProduct.assoc_tmul]
  rw [← H, h, map_zero]

end Local

variable {s : Set A} (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)] [∀ i, Algebra k (R i)]
  [∀ i, IsScalarTower k A (R i)] (hs : Ideal.span s = ⊤)

include hs in
theorem flat_cover (X : Global k A) :
    Flat X.op X.rule ↔ ∀ i, Flat (localOp (R i) X) (localRule (R i) X) := by
  refine ⟨fun h i => flat_local _ X h, fun h m => ?_⟩
  apply Module.eq_zero_of_isLocalized_span s hs
    (fun i => R i ⊗[A] (V ⊗[A] X.M))
    (fun i => TensorProduct.mk A (R i) (V ⊗[A] X.M) 1)
  intro i
  apply detect_tensor (R i) X (.powers i.val)
  rw [← restrict_curvature, h i, map_zero]

variable (k) in
def chartFlat : ObjectProperty (Charts k R) :=
  fun X => ∀ i, Flat (X.op i) (X.rule i)

def globalFlat (k A : Type u) [CommRing k] [CommRing A] [Algebra k A] :
    ObjectProperty (Global k A) := fun X => Flat X.op X.rule

variable {R} in
theorem flat_iso {X Y : Charts k R} (e : X ≅ Y) (h : chartFlat k R X) :
    chartFlat k R Y := by
  intro i
  apply flat_of_surjective (Family.lin e.hom i) (Family.hor e.hom i) _ (h i)
  intro y
  exact ⟨Family.lin e.inv i y, congrArg (fun f => Family.lin f i y) e.inv_hom_id⟩

variable [Finite s]

theorem descend_iff (X : Charts k R) :
    globalFlat k A ((descend k R hs).obj X) ↔ chartFlat k R X := by
  have h := flat_cover R hs ((descend k R hs).obj X)
  let u := (equivalence k R hs).unitIso.app X
  exact ⟨fun a => flat_iso u.symm (h.mp a), fun a => h.mpr (flat_iso u a)⟩

def restrictEquivalence {C D : Type*} [Category C] [Category D]
    (e : C ≌ D) (P : ObjectProperty C) (Q : ObjectProperty D)
    (h : ∀ X, P X → Q (e.functor.obj X)) (g : ∀ Y, Q Y → P (e.inverse.obj Y)) :
    P.FullSubcategory ≌ Q.FullSubcategory where
  functor := Q.lift (P.ι ⋙ e.functor) (fun X => h X.obj X.property)
  inverse := P.lift (Q.ι ⋙ e.inverse) (fun Y => g Y.obj Y.property)
  unitIso := NatIso.ofComponents (fun X => P.isoMk (e.unitIso.app X.obj))
    (fun f => e.unitIso.hom.naturality (P.ι.map f))
  counitIso := NatIso.ofComponents (fun Y => Q.isoMk (e.counitIso.app Y.obj))
    (fun f => e.counitIso.hom.naturality (Q.ι.map f))
  functor_unitIso_comp X := e.functor_unitIso_comp X.obj

variable (k) in
def integrable :
    (chartFlat k R).FullSubcategory ≌ (globalFlat k A).FullSubcategory :=
  restrictEquivalence (equivalence k R hs) _ _
    (fun X => (descend_iff R hs X).mpr) (fun Y => (flat_cover R hs Y).mp)

end
end GLCCurveFlat
