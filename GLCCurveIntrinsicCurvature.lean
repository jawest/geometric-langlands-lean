import GLCCurveExteriorMap
import GLCCurveHorizontalGlue

/-!
# Curvature with coefficients in an arbitrary affine module

The alternating product and d₁ are those of GLCCurveExterior. No frame
or projective embedding is chosen in the definition or its naturality.
-/

open TensorProduct KaehlerDifferential GLCCurveExterior GLCCurveConnectionGlue
namespace GLCCurveFlat
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 105000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
local notation "W" => Ω[A⁄k]
local notation "V" => (⋀[A]^2 W)
variable (C : M →+ (Ω[A⁄k] ⊗[A] M)) (hc : Leibniz k A M C)

def left (ω : W) : (W ⊗[A] M) →ₗ[A] (V ⊗[A] M) := (wedge A ω).rTensor M

theorem left_tmul (ω η : W) (x : M) :
    left ω (η ⊗ₜ[A] x) = wedge A ω η ⊗ₜ[A] x := rfl

theorem left_smul (a : A) (ω : W) (t : W ⊗[A] M) :
    left (a • ω) t = a • left ω t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, smul_add]
  | tmul η x => rw [left_tmul, left_tmul, map_smul, LinearMap.smul_apply,
      TensorProduct.smul_tmul']

def terms : W →+ M →+ (V ⊗[A] M) where
  toFun ω := {
    toFun m := dOne k A ω ⊗ₜ[A] m - left ω (C m)
    map_zero' := by simp
    map_add' x y := by rw [tmul_add, map_add, map_add]; abel }
  map_zero' := by
    apply AddMonoidHom.ext
    intro m
    change dOne k A 0 ⊗ₜ[A] m - left (0 : W) (C m) = 0
    simp [left]
  map_add' ω η := by
    apply AddMonoidHom.ext
    intro m
    have h : left (ω + η) (C m) = left ω (C m) + left η (C m) := by
      generalize C m = t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, add_add_add_comm]
      | tmul a b => rw [left_tmul, left_tmul, left_tmul, map_add, LinearMap.add_apply, add_tmul]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply, map_add,
      add_tmul, h]
    abel

def nextD (hc : Leibniz k A M C) : (W ⊗[A] M) →+ (V ⊗[A] M) :=
  TensorProduct.liftAddHom (terms C) (by
    intro a ω m
    change dOne k A (a • ω) ⊗ₜ[A] m - left (a • ω) (C m) =
      dOne k A ω ⊗ₜ[A] (a • m) - left ω (C (a • m))
    have hw := eq_neg_of_add_eq_zero_left (wedge_swap (R := A) (D k A a) ω)
    rw [hc, dOne_smul, add_tmul, left_smul, map_add, map_smul, left_tmul, hw, neg_tmul,
      tmul_smul, TensorProduct.smul_tmul']
    abel)

include hc in
theorem extend_tmul (ω : W) (m : M) :
    nextD C hc (ω ⊗ₜ[A] m) = dOne k A ω ⊗ₜ[A] m - left ω (C m) := rfl

include hc in
theorem extend_smul (a : A) (t : W ⊗[A] M) :
    nextD C hc (a • t) = left (D k A a) t + a • nextD C hc t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => rw [smul_add, map_add, ht, hu, map_add, map_add, smul_add, add_add_add_comm]
  | tmul ω m =>
    rw [TensorProduct.smul_tmul', extend_tmul, dOne_smul, add_tmul, left_smul, left_tmul,
      extend_tmul, smul_sub, TensorProduct.smul_tmul']
    abel

def curvature (hc : Leibniz k A M C) : M →ₗ[A] (V ⊗[A] M) where
  toFun m := nextD C hc (C m)
  map_add' m n := by rw [map_add, map_add]
  map_smul' a m := by
    rw [hc, map_add, extend_smul, extend_tmul, dOne_D, zero_tmul, RingHom.id_apply]
    abel

def Flat (hc : Leibniz k A M C) : Prop := ∀ m, curvature C hc m = 0

variable {C} {hc} {E : N →+ (Ω[A⁄k] ⊗[A] N)} {he : Leibniz k A N E}

include hc he in
theorem natural (f : M →ₗ[A] N) (h : Horizontal C E f) (m : M) :
    curvature E he (f m) = f.lTensor V (curvature C hc m) := by
  change nextD E he (E (f m)) = f.lTensor V (nextD C hc (C m))
  rw [h]
  generalize C m = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | tmul ω x =>
    rw [LinearMap.lTensor_tmul, extend_tmul, extend_tmul, map_sub, LinearMap.lTensor_tmul, h]
    congr 1
    generalize C x = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
    | tmul η y => rfl

theorem flat_of_surjective (f : M →ₗ[A] N) (h : Horizontal C E f)
    (hs : Function.Surjective f) (hC : Flat C hc) : Flat E he := by
  intro n
  obtain ⟨m,rfl⟩ := hs n
  rw [natural (hc := hc) (he := he) f h, hC, map_zero]

end
end GLCCurveFlat
