import GLCJetQuadraticMatrixProduct
import Mathlib.Tactic.Ring

namespace GLCJet.PolyCoordinates.Quadratic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
variable {R : Type*} [CommRing R] {m : Type*}
local notation "Mat" => Matrix m m R

def linear (s t : R) (U V : Mat) : Mat := s • U + t • V

def quadratic (half s t : R) (F₀₀ F₀₁ F₁₁ : Mat) : Mat :=
  (s*s*half) • F₀₀ + (s*t) • F₀₁ + (t*t*half) • F₁₁

def mixed (s₀ s₁ t₀ t₁ : R) (F₀₀ F₀₁ F₁₀ F₁₁ : Mat) : Mat :=
  (s₀*t₀) • F₀₀ + (s₀*t₁) • F₀₁ + (s₁*t₀) • F₁₀ + (s₁*t₁) • F₁₁

private theorem half_sq_add (half a b : R) (h : half+half = 1) :
    (a+b)*(a+b)*half = a*a*half + b*b*half + a*b := by
  calc
    _ = a*a*half + b*b*half + a*b*(half+half) := by ring
    _ = _ := by rw [h,mul_one]

/-- Polarization of the quadratic transport coefficients. The off-diagonal
coefficient is used for both orders because it is symmetric. -/
theorem quadratic_split (half s₀ s₁ t₀ t₁ : R) (h : half+half = 1)
    (F₀₀ F₀₁ F₁₁ : Mat) :
    quadratic half (s₀+t₀) (s₁+t₁) F₀₀ F₀₁ F₁₁ =
      quadratic half s₀ s₁ F₀₀ F₀₁ F₁₁ +
        quadratic half t₀ t₁ F₀₀ F₀₁ F₁₁ +
          mixed s₀ s₁ t₀ t₁ F₀₀ F₀₁ F₀₁ F₁₁ := by
  unfold quadratic mixed
  rw [half_sq_add _ _ _ h,half_sq_add _ _ _ h]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

variable [Fintype m]

theorem ordered_linear_product (s₀ s₁ t₀ t₁ : R) (U V : Mat) :
    linear s₀ s₁ U V * linear t₀ t₁ U V =
      mixed s₀ s₁ t₀ t₁ (U*U) (U*V) (V*U) (V*V) := by
  unfold linear mixed
  simp only [mul_add,add_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [mul_comm t₀ s₀,mul_comm t₀ s₁,mul_comm t₁ s₀,mul_comm t₁ s₁]
  abel

omit [Fintype m] in
theorem mixed_add (s₀ s₁ t₀ t₁ : R) (a b c d e f g h : Mat) :
    mixed s₀ s₁ t₀ t₁ (a+e) (b+f) (c+g) (d+h) =
      mixed s₀ s₁ t₀ t₁ a b c d + mixed s₀ s₁ t₀ t₁ e f g h := by
  simp only [mixed,smul_add]
  abel

/-- If the mixed derivative correction plus the ordered product has
symmetric off-diagonal coefficients, the mixed term is exactly the
polarization of the proposed single-edge quadratic coefficient. -/
theorem compare_correction (half s₀ s₁ t₀ t₁ : R) (hh : half+half = 1)
    (U V d₀₀ d₀₁ d₁₀ d₁₁ : Mat) (flat : d₀₁+U*V = d₁₀+V*U) :
    quadratic half (s₀+t₀) (s₁+t₁) (d₀₀+U*U) (d₀₁+U*V) (d₁₁+V*V) =
      quadratic half s₀ s₁ (d₀₀+U*U) (d₀₁+U*V) (d₁₁+V*V) +
      quadratic half t₀ t₁ (d₀₀+U*U) (d₀₁+U*V) (d₁₁+V*V) +
      mixed s₀ s₁ t₀ t₁ d₀₀ d₀₁ d₁₀ d₁₁ +
      linear s₀ s₁ U V * linear t₀ t₁ U V := by
  rw [quadratic_split _ _ _ _ _ hh, ordered_linear_product]
  let A := quadratic half s₀ s₁ (d₀₀+U*U) (d₀₁+U*V) (d₁₁+V*V) +
    quadratic half t₀ t₁ (d₀₀+U*U) (d₀₁+U*V) (d₁₁+V*V)
  change A + mixed s₀ s₁ t₀ t₁ (d₀₀+U*U) (d₀₁+U*V) (d₀₁+U*V) (d₁₁+V*V) =
    (A + mixed s₀ s₁ t₀ t₁ d₀₀ d₀₁ d₁₀ d₁₁) +
      mixed s₀ s₁ t₀ t₁ (U*U) (U*V) (V*U) (V*V)
  rw [add_assoc A, ← mixed_add, ← flat]

end
end GLCJet.PolyCoordinates.Quadratic
