import GLCProjectiveCartierPush

/-! Transfer to sections of the actual chart and overlap pushforwards.
Both sides use the same two-chart model. On forms the transition between
the dX and −dY frames has factor X⁻². -/

open Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
namespace GLC1.ProjectiveLine.Cartier
noncomputable section
universe u
open TwoChart Forms DeRham Cech Sections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k
variable (p : ℕ) [NeZero p] [CharP k p]

def onChart (i : Side.{u}) : Split (localD k i) (Chart k i) :=
  (affineSplit k i p).transport (localD k i) (chartCoord k i) (chartCoord k i)
    (localD_apply k i)

def readLog : Intersection k ≃ₗ[k] L₀ := (overlapCoordinate k).trans (logFrame k)

def onOverlap : Split (overlapD k) (Intersection k) :=
  (logSplit k p).transport (overlapD k) (overlapCoordinate k) (readLog k)
    (fun x => congrArg (logFrame k) (overlapD_apply k x))

theorem chart_class (i : Side.{u}) (s : Chart k i) (n : ℕ) :
    (chartCoord k i ((onChart k p i).one (Submodule.Quotient.mk s))).coeff n =
      (chartCoord k i s).coeff ((n + 1) * p - 1) := by
  rw [Split.one_mk]
  change (chartCoord k i ((chartCoord k i).symm (directForm k p (chartCoord k i s)))).coeff n = _
  rw [LinearEquiv.apply_symm_apply, directForm_coeff]

theorem overlap_class (s : Intersection k) (m : ℤ) :
    readLog k ((onOverlap k p).one (Submodule.Quotient.mk s)) m = readLog k s (p * m) := by
  rw [Split.one_mk]
  change readLog k ((readLog k).symm (selectP k p (readLog k s))) m = _
  rw [LinearEquiv.apply_symm_apply, selectP_coeff]

theorem log_difference (x y : k[X]) :
    logFrame k (difference k (-2) (x, y)) =
      chartRing k Side.zero (x * X) - chartRing k Side.infinity (y * X) := by
  rw [← form_log, ← form_log, jacobian_zero, jacobian_infinity, mul_one,
    difference_apply, map_sub]
  rfl

theorem section_forms (x : Pairs k) : readLog k (sectionDifference k (-2) x) =
    chartRing k Side.zero (chartCoord k Side.zero x.1 * X) -
    chartRing k Side.infinity (chartCoord k Side.infinity x.2 * X) := by
  change logFrame k (overlapCoordinate k (sectionDifference k (-2) x)) = _
  rw [compare_difference, log_difference]
  rfl

theorem section_functions (x : Pairs k) : overlapCoordinate k (sectionDifference k 0 x) =
    chartRing k Side.zero (chartCoord k Side.zero x.1) -
    chartRing k Side.infinity (chartCoord k Side.infinity x.2) := by
  rw [compare_difference, difference_apply, LaurentPolynomial.T_zero, mul_one]
  rfl

local notation "S₀" => onChart k p Side.zero
local notation "S∞" => onChart k p Side.infinity
local notation "Sₓ" => onOverlap k p

/-- The two restriction squares on forms, combined as the actual Čech difference. -/
theorem cartier_square (x : Pairs k) :
    (Sₓ).one (Submodule.Quotient.mk (sectionDifference k (-2) x)) =
      sectionDifference k (-2) ((S₀).one (Submodule.Quotient.mk x.1),
        (S∞).one (Submodule.Quotient.mk x.2)) := by
  apply (readLog k).injective
  rw [Split.one_mk, Split.one_mk, Split.one_mk, section_forms]
  simp only [onOverlap, onChart, Split.transport, logSplit, affineSplit, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, section_forms, directForm_X, extract_chart,
    map_sub]

theorem inverse_square (x : Pairs k) :
    (Sₓ).i₁ (sectionDifference k (-2) x) =
      sectionDifference k (-2) ((S₀).i₁ x.1, (S∞).i₁ x.2) := by
  apply (readLog k).injective
  rw [section_forms]
  simp only [onOverlap, onChart, Split.transport, logSplit, affineSplit, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, section_forms, inverseForm_X,
    AlgHom.toLinearMap_apply, expand_chart, map_sub]

theorem power_square (x : Pairs k) :
    (Sₓ).i₀ (sectionDifference k 0 x) =
      sectionDifference k 0 ((S₀).i₀ x.1, (S∞).i₀ x.2) := by
  apply (overlapCoordinate k).injective
  rw [section_functions]
  simp only [onOverlap, onChart, Split.transport, logSplit, affineSplit, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, section_functions, AlgHom.toLinearMap_apply,
    expand_chart, map_sub]

theorem projection_square (x : Pairs k) :
    (Sₓ).c₀ (sectionDifference k 0 x) =
      sectionDifference k 0 ((S₀).c₀ x.1, (S∞).c₀ x.2) := by
  apply (overlapCoordinate k).injective
  rw [section_functions]
  simp only [onOverlap, onChart, Split.transport, logSplit, affineSplit, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, section_functions, extract_chart, map_sub]

theorem homotopy_square (x : Pairs k) :
    (Sₓ).h (sectionDifference k (-2) x) =
      sectionDifference k 0 ((S₀).h x.1, (S∞).h x.2) := by
  apply (overlapCoordinate k).injective
  rw [section_functions]
  simp only [onOverlap, onChart, Split.transport, logSplit, affineSplit, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, section_forms, integrate_chart, map_sub]

theorem cartier_dlog : (Sₓ).one (Submodule.Quotient.mk (dlog k)) = dlog k := by
  have e : readLog k (dlog k) = T 0 := by
    change overlapCoordinate k ((overlapCoordinate k).symm (T (-1))) * T 1 = _
    rw [LinearEquiv.apply_symm_apply, ← LaurentPolynomial.T_add, neg_add_cancel]
  have he := select_stretch k p (T 0)
  rw [stretch_T, mul_zero] at he
  apply (readLog k).injective
  rw [Split.one_mk]
  change readLog k ((readLog k).symm (selectP k p (readLog k (dlog k)))) = _
  rw [LinearEquiv.apply_symm_apply, e, he]

end
end GLC1.ProjectiveLine.Cartier
