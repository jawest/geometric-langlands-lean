import GLCProjectiveCupModes

/-! A boundary supported by the zero chart tests both signs. With X on the left and X⁻¹ on the overlap, the two Leibniz contributions are −dX/X and dX/X. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cup
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k
local notation "H" => TrivSqZeroExt k k

def chartX : Cochains k := (read k).symm ((X, 0), (0, 0), 0)
def inverseX : Cochains k := (read k).symm (0, (T (-1), 0), 0)
def logForm : Cochains k := (0, 0, dlog k)

theorem chartX_read : read k (chartX k) = ((X, 0), (0, 0), 0) :=
  (read k).apply_symm_apply _

theorem inverseX_read : read k (inverseX k) = (0, (T (-1), 0), 0) :=
  (read k).apply_symm_apply _

theorem logForm_read : read k (logForm k) = (0, (0, 0), T (-1)) :=
  Prod.ext (map_zero (charts k)) (Prod.ext (map_zero ((overlapCoordinate k).prodCongr (charts k)))
    ((overlapCoordinate k).apply_symm_apply _))

theorem left_X : left k (X, 0) = T 1 := Polynomial.toLaurent_X

theorem deriv_inverse : deriv k (T (-1)) = -T (-2) := by
  change laurentFrame k (KaehlerDifferential.D k L (T (-1))) = _
  rw [D_inverse, map_smul, laurentFrame_dX, smul_eq_mul, mul_one]

theorem boundary_left :
    cup k (d k (chartX k)) (inverseX k) = -logForm k := by
  apply (read k).injective
  rw [read_cup, read_d, chartX_read, inverseX_read, map_neg, logForm_read]
  simp only [differential, multiply, map_zero, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, ← square_left, left_X, Prod.neg_mk, neg_zero]
  rw [show deriv k (T 1) = 1 from laurentFrame_dX k, one_mul, zero_sub]

theorem boundary_right :
    cup k (inverseX k) (d k (chartX k)) = 0 := by
  apply (read k).injective
  rw [read_cup, read_d, chartX_read, inverseX_read, map_zero]
  have h : right k (grad k (X, 0)) = 0 := by
    change chartRing k Side.infinity (RegularDR.chartDer k Side.infinity 0) = 0
    rw [map_zero, map_zero]
  simp only [differential, multiply, h, map_zero, zero_mul, mul_zero, add_zero, sub_zero]
  rfl

theorem derivative_term :
    cup k (chartX k) (d k (inverseX k)) = logForm k := by
  apply (read k).injective
  rw [read_cup, read_d, chartX_read, inverseX_read, logForm_read]
  have h : grad k 0 = 0 := Prod.ext (map_zero (RegularDR.chartDer k Side.zero))
    (map_zero (RegularDR.chartDer k Side.infinity))
  simp only [differential, multiply, h, left_X, map_zero, deriv_inverse, zero_mul,
    mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_neg, ← LaurentPolynomial.T_add]
  rfl

theorem logForm_ne : logForm k ≠ 0 := by
  intro e
  have h : (coeff k (logForm k)).snd = 1 := residue_dlog k
  rw [e, map_zero] at h
  exact zero_ne_one h

theorem boundary_ne : d k (chartX k) ≠ 0 := by
  intro h
  have e := boundary_left k
  rw [h, map_zero, LinearMap.zero_apply] at e
  exact logForm_ne k (neg_eq_zero.mp e.symm)

end
end GLC1.ProjectiveLine.Cup
