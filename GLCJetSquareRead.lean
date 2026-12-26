import GLCJetSquareChart
import GLCMixedPairPolynomialCoordinates

/-!
Actual order-two pair jets for the square chart. The left tensor factor
is fixed. The increment is the right image of x minus its left image.
-/
namespace GLCJet.SquareChart
noncomputable section
open scoped TensorProduct
open MvPolynomial CoefficientJet
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

abbrev I := KaehlerDifferential.ideal ℚ B
abbrev J := (B ⊗[ℚ] B) ⧸ I^3
def π : (B ⊗[ℚ] B) →ₐ[ℚ] J := Ideal.Quotient.mkₐ ℚ _
def left : B →ₐ[ℚ] J := π.comp Algebra.TensorProduct.includeLeft
def right : B →ₐ[ℚ] J := π.comp Algebra.TensorProduct.includeRight
def dx := right (chart x) - left (chart x)

theorem orientation : dx = π (1 ⊗ₜ[ℚ] (u^2) - (u^2) ⊗ₜ[ℚ] (1:B)) := by
  rw [dx, chart_x, map_sub]
  rfl

theorem cube_diff (b : B) : (right b - left b)^3 = 0 := by
  change (π ((1:B) ⊗ₜ[ℚ] b) - π (b ⊗ₜ[ℚ] (1:B)))^3 = 0
  rw [← map_sub, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.pow_mem_pow (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal ℚ b) 3)

/-- Reciprocal Jacobian. -/
def w : B := ↑(((two_unit (algebraMap ℚ B)).mul u_unit).unit⁻¹)

theorem jacobian : 2 * u * w = 1 := Units.mul_inv ((two_unit (algebraMap ℚ B)).mul u_unit).unit

section
variable {S : Type} [CommRing S]

theorem expand (a b v : S) (hv : 2*a*v = 1) (hc : (b-a)^3 = 0) :
    b = a + v * (b^2-a^2) - v^3 * (b^2-a^2)^2 := by
  have h : v * (b^2-a^2) = (b-a) + v * (b-a)^2 := by
    linear_combination (b-a) * hv
  rw [show v^3 * (b^2-a^2)^2 = v * (v * (b^2-a^2))^2 by ring, h]
  linear_combination (2*v^2 + v^3*(b-a)) * hc

theorem jacobian_map (f : B →+* S) : 2 * f u * f w = 1 := by
  simpa only [map_mul,map_ofNat,map_one] using congrArg f jacobian

end

/-- Identity of actual principal parts, before evaluation at a point. -/
theorem endpoint : right u = left u + left w * dx - left w ^ 3 * dx ^ 2 := by
  rw [dx,chart_x,map_pow,map_pow]
  exact expand _ _ _ (jacobian_map left.toRingHom) (cube_diff u)

local instance : Algebra P B := chart.toAlgebra
local instance : IsScalarTower ℚ P B := tower
local instance : Algebra.FormallyEtale P B := formallyEtale

abbrev Trunc := MvPolynomial (Fin 1) B ⧸ varsIdeal B (Fin 1)^3
def read : J ≃+* Trunc := MixedPairCoordinates.etalePairCoordinateEquiv ℚ (Fin 1) B 2

theorem read_left (b : B) : read (left b) = Ideal.Quotient.mk _ (C b) := by
  have h : EtaleTensor.leftPairJetRingEquiv ℚ P B 2
      (Ideal.Quotient.mk _ (MixedPairCoordinates.lower ℚ (Fin 1) B b)) = left b := by
    change Ideal.Quotient.mk _ (EtaleTensor.replaceSecond ℚ P B B (b ⊗ₜ[ℚ] (1:P))) =
      Ideal.Quotient.mk _ (b ⊗ₜ[ℚ] (1:B))
    rw [EtaleTensor.replaceSecond_tmul, map_one]
  let E := EtaleTensor.leftPairJetRingEquiv ℚ P B 2
  let M := MixedPairCoordinates.mixedTruncatedCoordinateEquiv ℚ (Fin 1) B 2
  let z := Ideal.Quotient.mk (EtaleTensor.pairLeftMixedIdeal ℚ P B ^ (2+1))
    (MixedPairCoordinates.lower ℚ (Fin 1) B b)
  calc
    read (left b) = M z := congrArg M ((congrArg E.symm h.symm).trans (E.symm_apply_apply z))
    _ = _ := congrArg (Ideal.Quotient.mk _)
      (MixedPairCoordinates.diagonalCoordinate_lower ℚ (Fin 1) B b)

theorem read_dx : read dx = Ideal.Quotient.mk _ (X (0 : Fin 1)) := by
  change read (π ((1:B) ⊗ₜ[ℚ] chart x) - π (chart x ⊗ₜ[ℚ] (1:B))) = _
  rw [← map_sub]
  exact MixedPairCoordinates.etalePairCoordinate_signed ℚ (Fin 1) B 2 0

def coordinate (i : Fin 3) : J →+ B :=
  (lowCoeff B (Fin 1) 3 (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt)).toAddMonoidHom.comp
      read.toRingHom.toAddMonoidHom

/-- Low coefficient of the second structure map, in the project's
actual étale pair coordinates. This is an order-two scalar read. -/
def op (i : Fin 3) (b : B) := coordinate i (right b)

theorem coordinate_monomial (i j : Fin 3) (b : B) :
    coordinate i (left b * dx ^ j.val) = if j.val = i.val then b else 0 := by
  change lowCoeff B (Fin 1) 3 (Finsupp.single 0 i.val)
    (by rw [Finsupp.degree_single]; exact i.isLt) (read (left b * dx ^ j.val)) = _
  rw [map_mul, map_pow, read_left, read_dx, ← map_pow, ← map_mul,
    lowCoeff_mk, coeff_C_mul, coeff_X_pow]
  simp only [(Finsupp.single_injective (M := ℕ) (0 : Fin 1)).eq_iff, mul_ite,mul_one,mul_zero]

theorem coordinate_value (i : Fin 3) : op i u =
    (if 0 = i.val then u else 0) + (if 1 = i.val then w else 0) -
    (if 2 = i.val then w^3 else 0) := by
  have h : right u = left u * dx ^ (0 : Fin 3).val +
      left w * dx ^ (1 : Fin 3).val - left (w^3) * dx ^ (2 : Fin 3).val := by
    rw [endpoint,map_pow]
    simp
  rw [op,h,map_sub,map_add,coordinate_monomial,coordinate_monomial,coordinate_monomial]
  rfl

end
end GLCJet.SquareChart
