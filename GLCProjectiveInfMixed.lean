import GLCProjectiveInfCompare
import GLCProjectiveInfRestrict

/-! Use X on the first chart and Y on the second. In signed frames the forms have coefficients 1 and −1, producing 1 + X⁻² on the overlap. -/

open CategoryTheory
namespace GLC1.ProjectiveLine.InfLine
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

def mixedGauge : Pairs k := (Cup.charts k).symm (X,X)

theorem mixed_chart : Cup.charts k (mixedGauge k) = (X,X) :=
  (Cup.charts k).apply_symm_apply _

theorem mixed_based : Rigid.atZero k (mixedGauge k) = 0 := by
  change (Cup.charts k (mixedGauge k)).1.coeff 0 = 0
  rw [mixed_chart]
  exact coeff_X_zero

def mixed : Line k .geometric true :=
  ⟨dZero k (mixedGauge k), (compatible_iff k _).mpr (dOne_dZero k _)⟩

def undo : mixed k ⟶ trivial k .geometric true :=
  arrow (mixedGauge k) ⟨(sub_zero _).symm, fun _ => mixed_based k⟩

theorem undo_unit : unitOf (undo k) = step (X,X) := congrArg step (mixed_chart k)

theorem undo_nontrivial : unitOf (undo k) ≠ 1 := by
  rw [undo_unit, ← step_zero]
  exact fun h => X_ne_zero (congrArg Prod.fst (step_injective h))

theorem mixed_transition :
    transition k (mixed k).data = step (T 1 - T (-1)) := by
  change step (overlapCoordinate k (sectionDifference k 0 (mixedGauge k))) = _
  rw [Cup.read_functions, mixed_chart]
  change step (toLaurent (X : k[X]) - LaurentPolynomial.invert (toLaurent (X : k[X]))) = _
  rw [toLaurent_X, LaurentPolynomial.invert_T]

theorem mixed_forms :
    forms k (mixed k).data = tiny (1,-1) := by
  change tiny (Cup.charts k (chartD k (mixedGauge k))) = _
  rw [Cup.read_grad, mixed_chart]
  change tiny (KaehlerDifferential.polynomialEquiv k (KaehlerDifferential.D k k[X] X),
    -KaehlerDifferential.polynomialEquiv k (KaehlerDifferential.D k k[X] X)) = _
  rw [KaehlerDifferential.polynomialEquiv_D, derivative_X]

theorem mixed_sign :
    rightForm k (forms k (mixed k).data) = tiny (-T (-2)) ∧
    Cup.deriv k ((transition k (mixed k).data).val.snd) = 1 + T (-2) := by
  have h : rightForm k (forms k (mixed k).data) = tiny (-T (-2)) := by
    rw [mixed_forms, rightForm,
      extend_tiny _ (show Cup.right k 0 * T (-2) = 0 by rw [map_zero, zero_mul])]
    change tiny (chartRing k Side.infinity (-1) * T (-2)) = _
    rw [map_neg, map_one, neg_one_mul]
  refine ⟨h, ?_⟩
  have e : Compatible k (mixed k).data := (mixed k).valid
  unfold Compatible at e
  rw [h, mixed_forms, leftForm, extend_tiny _ (map_zero (Cup.left k))] at e
  have f := (intertwines_iff _ (map_add (Cup.deriv k)) (Cup.deriv_mul k)
    (Derivation.map_one_eq_zero _) (Cup.left k (1,-1)) (-T (-2))
    (overlapCoordinate k (mixed k).data.1)).mp e
  change Cup.deriv k (overlapCoordinate k (mixed k).data.1) = _
  rw [← f, sub_neg_eq_add, show Cup.left k (1,-1) = 1 from map_one (chartRing k Side.zero)]

end
end GLC1.ProjectiveLine.InfLine
