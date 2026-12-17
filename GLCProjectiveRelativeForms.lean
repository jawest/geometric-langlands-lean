import GLCProjectiveRelativePower
import GLCProjectiveCartierSections

/-! Coordinate formulas for the split relative Frobenius and the actual Kähler pullbacks on the charts and intersection. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Relative
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry Polynomial TwoChart Forms DeRham Cech Sections KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "L₀" => LaurentPolynomial k
local notation "S₀" => onChart k p Side.zero
local notation "S∞" => onChart k p Side.infinity
local notation "Sₓ" => onOverlap k p

local notation "l₀" => Spec.map (CommRingCat.ofHom
  (AlgHom.toRingHom (chartRing k Side.zero))) ≫ chartMap k Side.zero

theorem relative_chart (i : Side.{u}) :
    chartMap k i ≫ relative k p ≫ (identify k p).inv =
      Spec.map (CommRingCat.ofHom (expand k p).toRingHom) ≫ chartMap k i := by
  rw [split_relative, Global.chart_power]

theorem relative_overlap :
    (l₀) ≫ relative k p ≫ (identify k p).inv =
      Spec.map (CommRingCat.ofHom (stretch k p).toRingHom) ≫ (l₀) := by
  rw [split_relative]
  exact Global.common_power k p

omit [NeZero p] in
theorem chart_zero (ω : Ω[k[X]⁄k]) : pullForm k (expand k p) ω = 0 := by
  have h : ω = polynomialEquiv k ω • D k k[X] X :=
    ((polynomialEquiv k).symm_apply_apply ω).symm.trans (polynomialEquiv_symm _ _)
  rw [h, pullForm_smul, pullForm_D, expand_X, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul, smul_zero]

omit [NeZero p] in
theorem overlap_zero (ω : Ω[L₀⁄k]) : pullForm k (stretch k p) ω = 0 := by
  have h : ω = laurentFrame k ω • D k L₀ (T 1) := by
    apply (laurentFrame k).injective
    rw [map_smul, laurentFrame_dX, smul_eq_mul, mul_one]
  rw [h, pullForm_smul, pullForm_D, stretch_T, ← LaurentPolynomial.T_pow,
    Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p,
    zero_smul, smul_zero]

/-- Express the overlap pullback using the dX frame. -/
def formMap : Intersection k →ₗ[k] Intersection k :=
  let e := (overlapCoordinate k).trans ((laurentFrame k).symm.restrictScalars k)
  e.symm.toLinearMap.comp ((pullForm k (stretch k p)).comp e.toLinearMap)

omit [NeZero p] in
theorem formMap_zero (s : Intersection k) : formMap k p s = 0 := by
  simp only [formMap, LinearMap.comp_apply, overlap_zero, map_zero]

theorem chart_function (i : Side.{u}) (s : Chart k i) :
    chartCoord k i ((onChart k p i).i₀ s) = expand k p (chartCoord k i s) :=
  (chartCoord k i).apply_symm_apply _

theorem overlap_function (s : Intersection k) :
    overlapCoordinate k ((Sₓ).i₀ s) = stretch k p (overlapCoordinate k s) :=
  (overlapCoordinate k).apply_symm_apply _

end
end GLC1.ProjectiveLine.Cartier.Relative
