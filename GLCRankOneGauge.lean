import GLCRankOneFrameChange

/-!
# Unit changes of frame act on affine rank-one cocycles

The coboundary of a unit is itself a normalized cocycle. Multiplying by
it changes the chosen frame. These changes compose on the actual invariant
modules, without requiring faithful flatness for the formulas.
-/

open TensorProduct GLCRankOneUnitCocycle GLCRankOneFrameChange
open GLCAmitsurCoaction (invariants)
namespace GLCRankOneGauge
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
universe u v
variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
local notation "C" => (B ⊗[A] B)
local notation "I[" W "]" => invariants A B B (datum A B W)

/-- The coboundary uses the inverse unit in the first factor and the unit in the second. -/
def coboundary (w : Bˣ) : Cˣ :=
  Units.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] C).toMonoidHom w⁻¹ *
    Units.map (Algebra.TensorProduct.includeRight : B →ₐ[A] C).toMonoidHom w

@[simp] theorem coboundary_val (w : Bˣ) :
    (coboundary A B w : C) = (↑w⁻¹ : B) ⊗ₜ[A] (w : B) := by
  change ((↑w⁻¹ : B) ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] (w : B)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

@[simp] theorem coboundary_one : coboundary A B 1 = 1 := by
  apply Units.ext
  rw [coboundary_val]
  rfl

theorem coboundary_mul (w v : Bˣ) :
    coboundary A B (w * v) = coboundary A B w * coboundary A B v := by
  apply Units.ext
  simp only [coboundary_val, Units.val_mul, mul_inv_rev,
    Algebra.TensorProduct.tmul_mul_tmul, mul_comm (↑v⁻¹ : B) (↑w⁻¹ : B)]

theorem coboundary_cocycle (w : Bˣ) :
    face12 A B (coboundary A B w : C) * face23 A B (coboundary A B w : C) =
      face13 A B (coboundary A B w : C) := by
  rw [coboundary_val, face12_tmul, face23_tmul, face13_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, Units.mul_inv, one_mul]

variable (U : Cocycle A B)

/-- Change the frame by w, multiplying its transition by the coboundary. -/
def reframe (w : Bˣ) : Cocycle A B where
  coeff := coboundary A B w * U.coeff
  normalized := by
    simp only [Units.val_mul, map_mul, U.normalized, mul_one, coboundary_val,
      diagonal_tmul, Units.inv_mul]
  cocycle := by
    simp only [Units.val_mul, map_mul]
    calc
      _ = (face12 A B (coboundary A B w : C) * face23 A B (coboundary A B w : C)) *
          (face12 A B (U.coeff : C) * face23 A B (U.coeff : C)) := by ac_rfl
      _ = _ := by rw [coboundary_cocycle, U.cocycle]

@[simp] theorem reframe_coeff (w : Bˣ) :
    ((reframe A B U w).coeff : C) =
      ((↑w⁻¹ : B) ⊗ₜ[A] (w : B)) * (U.coeff : C) := by
  change (coboundary A B w : C) * (U.coeff : C) = _
  rw [coboundary_val]

private theorem cocycle_ext {U V : Cocycle A B} (h : U.coeff = V.coeff) : U = V := by
  cases U
  cases V
  cases h
  rfl

@[simp] theorem reframe_one : reframe A B U 1 = U := by
  apply cocycle_ext A B
  change coboundary A B 1 * U.coeff = U.coeff
  rw [coboundary_one, one_mul]

theorem reframe_mul (w v : Bˣ) :
    reframe A B U (w * v) = reframe A B (reframe A B U w) v := by
  apply cocycle_ext A B
  change coboundary A B (w * v) * U.coeff =
    coboundary A B v * (coboundary A B w * U.coeff)
  rw [coboundary_mul]
  ac_rfl

@[simp] theorem reframe_inverse (w : Bˣ) :
    reframe A B (reframe A B U w) w⁻¹ = U := by
  rw [← reframe_mul, mul_inv_cancel, reframe_one]

theorem reframe_compatible (w : Bˣ) :
    Compatible A B U (reframe A B U w) (w : B) := by
  unfold Compatible
  rw [reframe_coeff, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, Units.mul_inv, one_mul]

/-- The canonical base-module isomorphism for the specified frame change. -/
def reframeIso (w : Bˣ) : I[U] ≃ₗ[A] I[reframe A B U w] :=
  invariantEquiv A B U (reframe A B U w) w (reframe_compatible A B U w)

@[simp] theorem reframeIso_val (w : Bˣ) (m : I[U]) :
    (reframeIso A B U w m).val = m.val * (w : B) := rfl

/-- Sequential frame changes agree with their product on invariant sections.
Equality of the two target submodules is `reframe_mul`. -/
theorem reframeIso_mul_val (w v : Bˣ) (m : I[U]) :
    (reframeIso A B (reframe A B U w) v (reframeIso A B U w m)).val =
      (reframeIso A B U (w * v) m).val := by
  simp only [reframeIso_val, Units.val_mul, mul_assoc]

end
end GLCRankOneGauge
