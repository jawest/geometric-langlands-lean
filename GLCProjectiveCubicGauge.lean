import GLCProjectiveNilObstruction
import GLCProjectiveEffectiveHorizontal

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Cubic
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart NilGauge Weight Cartier.Direct
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]

/-! In the convention e∞ = t e₀ a gauge to the trivial line multiplies by
u on the zero chart and v at infinity, so t = product u⁻¹ v. -/

variable {I : Ideal R} {t : (LaurentPolynomial R)ˣ} {w : R[X] × R[X]}

theorem near_inverse {a : R[X]ˣ} (h : Near I a) : Near I a⁻¹ := by
  unfold Near at *
  convert h.times (-(a⁻¹).val.toLaurent) using 1
  rw [mul_neg, sub_mul, ← map_mul, Units.mul_inv, map_one, one_mul, neg_sub]

theorem normalized_gauge (e : IsNilpotent I) (h : Small I (t.val - 1)) :
    ∃ u v : R[X]ˣ, origin u = 1 ∧ Near I u ∧ Near I v ∧ t = product u⁻¹ v := by
  obtain ⟨a,b,c,d,ha,hb,hc⟩ := NilGauge.factor e h
  exact ⟨a⁻¹,b * const c,by rw [map_inv,d.1,inv_one],near_inverse ha,
    hb.mul (near_const hc),by rw [inv_inv]; exact Units.ext d.absorb⟩

theorem constant_pair (a b : R[X]ˣ) (c : Rˣ) :
    product (a * const c)⁻¹ (b * const c) = product a⁻¹ b := by
  rw [mul_inv, ← map_inv]
  apply Units.ext
  rw [move_const,inv_mul_cancel,Units.val_one,map_one,mul_one]

theorem ambiguity (u v a b : R[X]ˣ) (hu : origin u = 1)
    (h : product a⁻¹ b = product u⁻¹ v) : a = u * const (origin a) ∧ b = v * const (origin a) := by
  have g := constant_pair a b (origin a)⁻¹
  obtain ⟨ha,hb⟩ := product_injective
    (show origin (a * const (origin a)⁻¹)⁻¹ = 1 by
      rw [map_inv,map_mul,origin_const,mul_inv_cancel,inv_one])
    (by rw [map_inv,hu,inv_one]) (g.trans h)
  rw [map_inv] at ha hb
  exact ⟨mul_inv_eq_iff_eq_mul.mp (inv_injective ha), mul_inv_eq_iff_eq_mul.mp hb⟩

theorem signed (u v : R[X]ˣ) (h : Compatible (product u⁻¹ v) w) :
    derivative u.val = u.val * w.1 ∧ -derivative v.val = v.val * w.2 := by
  have a := (compatible_iff _ _).mp h
  rw [logarithmic_product] at a
  rw [detect_forms R a, potentials,inv_inv]
  constructor
  · change derivative u.val = u.val * -(u.val * derivative (u⁻¹).val)
    have d : derivative (u.val * (u⁻¹).val) = _ := derivative_mul
    rw [Units.mul_inv,derivative_one] at d
    rw [← eq_neg_of_add_eq_zero_left d.symm, ← mul_assoc, mul_comm u.val,
      mul_assoc, Units.mul_inv, mul_one]
  · change _ = v.val * ((v⁻¹).val * _)
    rw [← mul_assoc, Units.mul_inv,one_mul]

theorem trivial : Compatible (1 : (LaurentPolynomial R)ˣ) (0,0) := by
  rw [compatible_iff, logarithmic, Units.val_one, Derivation.map_one_eq_zero,mul_zero]
  exact map_zero _

end
end GLC1.ProjectiveLine.Cubic
