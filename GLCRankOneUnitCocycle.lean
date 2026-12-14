import GLCRankOneInvariantPairing

/-!
# Affine unit Čech cocycles

The three faces are algebra maps on tensor-product rings. A normalized
unit cocycle gives a coaction on the free rank-one module over the cover.
This does not compare quasi-coherent pullback sheaves.
-/

open TensorProduct
namespace GLCRankOneUnitCocycle
open GLCAmitsurCoaction (Datum counit invariants)
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
local notation "C" => (B ⊗[A] B)
local notation "T" => (B ⊗[A] (B ⊗[A] B))

def face12 : C →ₐ[A] T :=
  Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeLeft

def face13 : C →ₐ[A] T :=
  Algebra.TensorProduct.map (AlgHom.id A B) Algebra.TensorProduct.includeRight

def face23 : C →ₐ[A] T := Algebra.TensorProduct.includeRight

def diagonal : C →ₐ[A] B := Algebra.TensorProduct.lmul' A

@[simp] theorem face12_tmul (b c : B) :
    face12 A B (b ⊗ₜ[A] c) = b ⊗ₜ[A] (c ⊗ₜ[A] (1 : B)) := rfl

@[simp] theorem face13_tmul (b c : B) :
    face13 A B (b ⊗ₜ[A] c) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] c) := rfl

@[simp] theorem face23_tmul (b c : B) :
    face23 A B (b ⊗ₜ[A] c) = (1 : B) ⊗ₜ[A] (b ⊗ₜ[A] c) := rfl

@[simp] theorem diagonal_tmul (b c : B) :
    diagonal A B (b ⊗ₜ[A] c) = b * c := rfl

/-- A normalized rank-one cocycle stated on the actual overlap rings. -/
structure Cocycle where
  coeff : Cˣ
  normalized : diagonal A B (coeff : C) = 1
  cocycle : face12 A B (coeff : C) * face23 A B (coeff : C) = face13 A B (coeff : C)

private def rho (z : C) : B →ₗ[B] C where
  toFun b := b • z
  map_add' b c := add_smul b c z
  map_smul' b c := mul_smul b c z

private theorem rho_apply (z : C) (b : B) :
    rho A B z b = (b ⊗ₜ[A] (1 : B)) * z := by
  change b • z = _
  rw [Algebra.smul_def]
  rfl

private theorem counit_eq_diagonal (z : C) :
    counit A B B z = diagonal A B z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b c => simp [smul_eq_mul]
  | add x y hx hy => rw [map_add, hx, hy, map_add]

private theorem tensor_rho (z x : C) :
    AlgebraTensorModule.lTensor B B ((rho A B z).restrictScalars A) x =
      face12 A B x * face23 A B z := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add, add_mul]
  | tmul b c =>
    simp only [AlgebraTensorModule.lTensor_tmul, LinearMap.restrictScalars_apply,
      rho_apply, face12_tmul, face23, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]

private theorem tensor_unit (x : C) :
    AlgebraTensorModule.lTensor B B (GLCAmitsurModule.unit A B B) x = face13 A B x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, map_add]
  | tmul b c => simp [GLCAmitsurModule.unit_apply]

variable (U : Cocycle A B)

/-- On B the coaction multiplies the left inclusion by the cocycle. -/
def datum : Datum A B B where
  rho := rho A B U.coeff
  counit_rho b := by
    rw [rho_apply, counit_eq_diagonal, map_mul, diagonal_tmul, U.normalized, mul_one, mul_one]
  coassoc b := by
    rw [tensor_rho, tensor_unit, rho_apply, map_mul, map_mul, mul_assoc, U.cocycle]
    simp

@[simp] theorem datum_rho (b : B) :
    (datum A B U).rho b = (b ⊗ₜ[A] (1 : B)) * (U.coeff : C) :=
  rho_apply A B U.coeff b

@[simp] theorem datum_rho_one : (datum A B U).rho 1 = (U.coeff : C) := by
  rw [datum_rho, ← Algebra.TensorProduct.one_def, one_mul]

/-- Inverting the overlap coefficient inverts a normalized unit cocycle. -/
def inverse : Cocycle A B where
  coeff := U.coeff⁻¹
  normalized := by
    have h := congrArg (diagonal A B) (Units.mul_inv U.coeff)
    simpa only [Units.val_mul, map_mul, Units.val_one, map_one, U.normalized, one_mul] using h
  cocycle := by
    have h : Units.map (face12 A B).toMonoidHom U.coeff *
        Units.map (face23 A B).toMonoidHom U.coeff =
        Units.map (face13 A B).toMonoidHom U.coeff := Units.ext U.cocycle
    have h' := congrArg (fun x : Tˣ => x⁻¹) h
    simpa only [mul_inv_rev, mul_comm, ← map_inv, Units.val_mul, Units.coe_map] using
      congrArg (fun x : Tˣ => (x : T)) h'

/-- The cocycle and its inverse give the previously constructed charts. -/
theorem invariant_chart_cover [Module.FaithfullyFlat A B] :
    ∃ (k : ℕ) (s : Fin k → A), (∑ i, s i) = 1 ∧
      ∀ i, Nonempty ((Localization.Away (s i) ⊗[A] invariants A B B (datum A B U))
        ≃ₗ[Localization.Away (s i)] Localization.Away (s i)) := by
  apply GLCRankOneInvariantPairing.invariant_chart_cover A B
    (datum A B U) (datum A B (inverse A B U))
  simpa only [datum_rho_one] using Units.mul_inv U.coeff

end
end GLCRankOneUnitCocycle
