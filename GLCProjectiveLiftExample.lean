import GLCProjectiveLiftEquivalence
import GLCProjectiveInfMixed

/-! In the trivial line, the lifted basis 1 + ε(X,Y) produces precisely the previous mixed object. The gauge carrying its coordinates back to the original ones is nonconstant and based. -/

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
local notation "B" => DualNumber P
local notation "W" => DualNumber L

def plane : Atlas k := standard (trivial k .geometric false)

def usual : Generator (plane k) := standardOne (trivial k .geometric false)

def tilted : Generator (plane k) := generators (plane k).red (usual k) (X,X)

def returnMap := showMap (𝟙 (plane k)) (tilted k) (usual k)

theorem return_unit : unitOf (returnMap k) = step (X,X) := by
  refine (show_unit _ _ _).trans ?_
  exact Units.ext (ratio_unique (plane k).red (tilted k) (usual k) (step (X,X)).val rfl).symm

theorem new_basis : tilted k ≠ usual k := by
  intro h
  have e : unitOf (undo k) = 1 := by
    rw [undo_unit, ← return_unit, returnMap, h, show_id, unit_id]
  exact undo_nontrivial k e

theorem return_parameter : (returnMap k).val = mixedGauge k :=
  (Cup.charts k).injective ((step_injective (return_unit k)).trans (mixed_chart k).symm)

theorem return_based : atOrigin k (returnMap k).val = 1 :=
  (fixed_iff k _).mpr ((congrArg (Rigid.atZero k) (return_parameter k)).trans (mixed_based k))

theorem tilted_data : (present (plane k) false (tilted k)).data = (mixed k).data := by
  have h := (boundary (returnMap k)).1
  have z : present (plane k) false (usual k) = trivial k .geometric false := recover _
  rw [return_parameter, z] at h
  change _ = _ - (0 : Middle k) at h
  rw [sub_zero] at h
  exact h.symm

theorem rational_lift :
    tilted ℚ ≠ usual ℚ ∧ unitOf (returnMap ℚ) = step (X,X) ∧
    atOrigin ℚ (returnMap ℚ).val = 1 ∧
    (crossing (plane ℚ) (tilted ℚ)).val = step (T 1 - T (-1)) ∧
    potential (plane ℚ).nabla (tilted ℚ) = tiny (1,-1) := by
  have h := present_spec (plane ℚ) false (tilted ℚ)
  rw [tilted_data, mixed_transition, mixed_forms] at h
  exact ⟨new_basis ℚ, return_unit ℚ, return_based ℚ, h.1.symm, h.2.symm⟩

end
end GLC1.ProjectiveLine.InfLine
