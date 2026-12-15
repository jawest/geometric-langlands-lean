import GLCAffineSpecRoutes

/-!
# Recognition of the geometric triple cocycle

The geometric hypothesis concerns only actual base changes of a supplied
isomorphism over the affine double overlap. First compare its two routes
on the spectrum of the triple tensor. Faithfulness of Spec then detects
exactly the braid used by the multiplicative converse.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open GLCAffineOverlapScheme GLCAffineTripleOverlap GLCAffineTripleScalar
open GLCAffineOverlapModule GLCAffineCechAlgebra GLCAffineCechAlgebraConverse
open GLCAffineSpecRecognition

namespace GLCAffineSpecBraid
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 600

variable (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C]
attribute [local instance] GLCAffineCechAlgebra.overlapAlgebra
variable (e : OverIso A B C)
variable [Algebra A C] [IsScalarTower A B C]
local notation "E" => (B ⊗[A] C)
local notation "W" => (B ⊗[A] E)
local notation "F" => coordinates A B C (toAlgebra A B C e)
local notation "S" => flipSlots A B C
local notation "M" => act A B C e

/-- The two geometric routes are equal exactly when their coordinate
maps agree on the spectrum of the triple tensor. -/
theorem cocycle_iff_routes : Cocycle A B C e ↔ M ≫ S ≫ M = S ≫ M ≫ S := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := start_tensor A B C
    have h₁ := via_second A B C e hz
    have h₂ := direct A B C e hz
    have eq : (face23 A B C e).hom ≫ (face12 A B C e).hom = (face13 A B C e).hom :=
      congrArg Iso.hom (show face23 A B C e ≪≫ face12 A B C e = face13 A B C e from h)
    rw [eq, Category.id_comp] at h₁
    rw [Category.id_comp] at h₂
    exact frame_unique A B C h₁ h₂
  · intro h
    obtain ⟨w, hw⟩ := start_endpoint A B C
    have h₁ := via_second A B C e hw
    have h₂ := direct A B C e hw
    rw [h, Category.id_comp] at h₁
    rw [Category.id_comp] at h₂
    apply Iso.ext
    exact endpoint_unique A B C h₁ h₂

local notation "m₀" => Algebra.TensorProduct.map (AlgHom.id A B) F
local notation "s₀" => Algebra.TensorProduct.leftComm A B B C
local notation "J" => GLCAmitsurTriple.swap A B C
local notation "N" => LinearMap.lTensor B (AlgHom.toLinearMap F)

theorem act_apply (y : W) : m₀ y = N y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Algebra B C] [IsScalarTower A B C] in
theorem flip_apply (y : W) : s₀ y = J y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul b x =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul d c => rfl
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The scheme cocycle is equivalent to the tensor braid on all tensors.
Neither diagonal compatibility nor flatness is used. -/
theorem cocycle_iff_braid :
    Cocycle A B C e ↔ ∀ y : W, N (J (N y)) = J (N (J y)) := by
  rw [cocycle_iff_routes, act, flipSlots, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj]
  constructor
  · intro h y
    have hy : m₀ (s₀ (m₀ y)) = s₀ (m₀ (s₀ y)) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) y
    simpa only [act_apply, flip_apply] using hy
  · intro h
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    change m₀ (s₀ (m₀ y)) = s₀ (m₀ (s₀ y))
    simp only [act_apply, flip_apply, h]

/-- Supply both laws of the algebra converse from geometric equations. -/
theorem laws_of_geometry
    (hd : sectionSecond A B C ≫ e.val.hom = sectionFirst A B C)
    (hc : Cocycle A B C e) : Laws A B C (toAlgebra A B C e) where
  diagonal := (diagonal_iff A B C e).mp hd
  cocycle := (cocycle_iff_braid A B C e).mp hc

/-- A supplied isomorphism satisfying the geometric laws comes from a
multiplicative coaction on the specified algebra C. -/
theorem exists_coaction
    (hd : sectionSecond A B C ≫ e.val.hom = sectionFirst A B C)
    (hc : Cocycle A B C e) :
    ∃ d : GLCAmitsurAlgebra.Datum A B C, specTransition A B C d = e.val := by
  let h := laws_of_geometry A B C e hd hc
  refine ⟨toDatum A B C (toAlgebra A B C e) h, ?_⟩
  change (toScheme A B C (transition A B C (toDatum A B C (toAlgebra A B C e) h))).val = _
  rw [transition_toDatum, toScheme_toAlgebra]

/-- In particular, the actual base changes of a coaction transition satisfy
the geometric cocycle. -/
theorem specTransition_cocycle (d : GLCAmitsurAlgebra.Datum A B C) :
    Cocycle A B C ⟨specTransition A B C d, specTransition_fst A B C d⟩ := by
  apply (cocycle_iff_braid A B C _).mpr
  rw [toAlgebra_specTransition]
  exact (transition_laws A B C d).cocycle

end
end GLCAffineSpecBraid
