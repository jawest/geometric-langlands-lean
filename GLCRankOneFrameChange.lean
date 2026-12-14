import GLCRankOneUnitCocycle

/-!
# Affine frame changes on invariant modules

An overlap relation between two normalized unit cocycles descends scalar
multiplication to a map on invariant modules. A unit gives an isomorphism.
The comparison after scalar extension uses effective module recovery.
-/

open TensorProduct GLCRankOneUnitCocycle
open GLCAmitsurCoaction (invariants)
namespace GLCRankOneFrameChange
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
variable (U V : Cocycle A B)
local notation "C" => (B ⊗[A] B)
local notation "I[" W "]" => invariants A B B (datum A B W)

/-- The equation for scalar multiplication by w to intertwine two cocycles. -/
def Compatible (w : B) : Prop :=
  (w ⊗ₜ[A] (1 : B)) * (V.coeff : C) = ((1 : B) ⊗ₜ[A] w) * (U.coeff : C)

/-- Even a nonunit coefficient gives a linear map of invariant modules. -/
def invariantMap (w : B) (h : Compatible A B U V w) : I[U] →ₗ[A] I[V] where
  toFun m := ⟨m.val * w, by
    have hm : (datum A B U).rho m.val = (1 : B) ⊗ₜ[A] m.val := m.property
    change (datum A B V).rho (m.val * w) = (1 : B) ⊗ₜ[A] (m.val * w)
    rw [datum_rho] at hm
    calc
      (datum A B V).rho (m.val * w) =
          (m.val ⊗ₜ[A] (1 : B)) * ((w ⊗ₜ[A] (1 : B)) * (V.coeff : C)) := by
        rw [datum_rho, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      _ = ((m.val ⊗ₜ[A] (1 : B)) * (U.coeff : C)) * ((1 : B) ⊗ₜ[A] w) := by
        rw [h]
        ac_rfl
      _ = _ := by rw [hm, Algebra.TensorProduct.tmul_mul_tmul, one_mul]⟩
  map_add' m n := Subtype.ext (add_mul m.val n.val w)
  map_smul' a m := Subtype.ext (by
    change (a • m.val) * w = a • (m.val * w)
    simp only [Algebra.smul_def, mul_assoc])

@[simp] theorem invariantMap_val (w : B) (h : Compatible A B U V w) (m : I[U]) :
    (invariantMap A B U V w h m).val = m.val * w := rfl

theorem compatible_inverse (w : Bˣ) (h : Compatible A B U V w) :
    Compatible A B V U (↑w⁻¹ : B) := by
  change ((↑w⁻¹ : B) ⊗ₜ[A] (1 : B)) * (U.coeff : C) =
    ((1 : B) ⊗ₜ[A] (↑w⁻¹ : B)) * (V.coeff : C)
  let l : C := (↑w⁻¹ : B) ⊗ₜ[A] (1 : B)
  let r : C := (1 : B) ⊗ₜ[A] (↑w⁻¹ : B)
  have hl : l * ((w : B) ⊗ₜ[A] (1 : B)) = 1 := by
    dsimp only [l]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, mul_one]
    rfl
  have hr : r * ((1 : B) ⊗ₜ[A] (w : B)) = 1 := by
    dsimp only [r]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Units.inv_mul, mul_one]
    rfl
  change (l * (U.coeff : C)) = r * (V.coeff : C)
  have hh := congrArg (fun z : C => l * r * z) h
  change l * r * (((w : B) ⊗ₜ[A] (1 : B)) * (V.coeff : C)) =
    l * r * (((1 : B) ⊗ₜ[A] (w : B)) * (U.coeff : C)) at hh
  calc
    l * (U.coeff : C) = l * (r * ((1 : B) ⊗ₜ[A] (w : B))) * (U.coeff : C) := by
      rw [hr, mul_one]
    _ = l * r * (((1 : B) ⊗ₜ[A] (w : B)) * (U.coeff : C)) := by ac_rfl
    _ = l * r * (((w : B) ⊗ₜ[A] (1 : B)) * (V.coeff : C)) := hh.symm
    _ = r * (l * ((w : B) ⊗ₜ[A] (1 : B))) * (V.coeff : C) := by ac_rfl
    _ = _ := by rw [hl, mul_one]

/-- An invertible frame change gives an isomorphism over the base ring. -/
def invariantEquiv (w : Bˣ) (h : Compatible A B U V w) : I[U] ≃ₗ[A] I[V] :=
  LinearEquiv.ofLinear (invariantMap A B U V w h)
    (invariantMap A B V U (↑w⁻¹ : B) (compatible_inverse A B U V w h))
    (by
      apply LinearMap.ext
      intro m
      apply Subtype.ext
      change m.val * (↑w⁻¹ : B) * (w : B) = m.val
      rw [mul_assoc, Units.inv_mul, mul_one])
    (by
      apply LinearMap.ext
      intro m
      apply Subtype.ext
      change m.val * (w : B) * (↑w⁻¹ : B) = m.val
      rw [mul_assoc, Units.mul_inv, mul_one])

@[simp] theorem invariantEquiv_val (w : Bˣ) (h : Compatible A B U V w) (m : I[U]) :
    (invariantEquiv A B U V w h m).val = m.val * (w : B) := rfl

@[simp] theorem invariantEquiv_symm_val (w : Bˣ) (h : Compatible A B U V w) (m : I[V]) :
    ((invariantEquiv A B U V w h).symm m).val = m.val * (↑w⁻¹ : B) := rfl

/-- On the actual scalar extension, the descended map is multiplication
by w under both recovery isomorphisms. -/
theorem recover_invariantMap [Module.FaithfullyFlat A B] (w : B)
    (h : Compatible A B U V w) (x : B ⊗[A] I[U]) :
    GLCAmitsurEffective.recover A B B (datum A B V)
        (AlgebraTensorModule.lTensor B B (invariantMap A B U V w h) x) =
      GLCAmitsurEffective.recover A B B (datum A B U) x * w := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b m =>
    simp only [AlgebraTensorModule.lTensor_tmul, GLCAmitsurEffective.recover_tmul,
      invariantMap_val, smul_eq_mul, mul_assoc]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, add_mul]

end
end GLCRankOneFrameChange
