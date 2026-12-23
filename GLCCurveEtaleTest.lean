import GLCCurveEtale

/-! A quadratic change of differential coordinate away from its critical point. -/
open GLCCurveEtale KaehlerDifferential Polynomial
namespace CurveEtaleSmoke
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 600000
local notation "P" => ℚ[X]
local notation "d" => D ℚ P
local notation "e" => polynomialEquiv ℚ
def u : P := X * X + X
def g : P := e (d u)
local notation "B" => Localization.Away g
local notation "ι" => algebraMap P B

theorem jacobian : g = X + X + 1 := by
  rw [g, polynomialEquiv_D, u, map_add, derivative_mul, derivative_X, one_mul, mul_one]

theorem good : IsUnit (evalRingHom (1 : ℚ) g) := by
  rw [isUnit_iff_ne_zero, jacobian]
  norm_num

def atOne : B →+* ℚ := IsLocalization.Away.lift g good

theorem read (p : P) : atOne (ι p) = evalRingHom (1 : ℚ) p :=
  IsLocalization.Away.lift_eq g good p

theorem chart_read :
    letI : Algebra.FormallyEtale P B :=
      Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
    atOne (extend B e (D ℚ B (ι u))) = 3 := by
  letI : Algebra.FormallyEtale P B :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers g)
  rw [chart_derivative, read, ← polynomialEquiv_D, ← show g = e (d u) from rfl, jacobian]
  norm_num

theorem critical : ¬ (∃! f : Ω[P⁄ℚ] ≃ₗ[P] P, f (d u) = 1) := by
  rw [frame_iff e]
  intro h
  have bad := h.map (evalRingHom (-1/2 : ℚ))
  change IsUnit (evalRingHom (-1/2 : ℚ) g) at bad
  rw [isUnit_iff_ne_zero, jacobian] at bad
  norm_num at bad

theorem dx_value : atOne (ι (e (connection (d u) (X + 1)))) = 7 := by
  rw [read, connection_apply, map_add, map_smul, smul_eq_mul, ← show g = e (d u) from rfl,
    jacobian, polynomialEquiv_D]
  norm_num

/-- At X=1, ∇(X+1) for ∇=d+du has coefficients 7 in dX and 7/3 in du. -/
theorem du_value : ∃ f : Ω[B⁄ℚ] ≃ₗ[B] B, f (D ℚ B (ι u)) = 1 ∧
    atOne (f (connection (D ℚ B (ι u)) (ι (X+1)))) = 7/3 := by
  letI : IsLocalization.Away (e (d u)) B := inferInstanceAs (IsLocalization.Away g B)
  obtain ⟨f,⟨hf,h⟩,_⟩ := away_change B e u
  refine ⟨f,hf,?_⟩
  have w := congrArg atOne (h (d u) (X+1))
  have hj : atOne (ι (e (d u))) = 3 := by
    rw [read, ← show g = e (d u) from rfl, jacobian]
    norm_num
  rw [map_D, map_mul, dx_value, hj] at w
  exact (eq_div_iff (by norm_num : (3 : ℚ) ≠ 0)).mpr (by rw [mul_comm]; exact w.symm)

end
end CurveEtaleSmoke
