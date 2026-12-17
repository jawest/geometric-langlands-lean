import GLCProjectiveEffectiveRead

/-! Use the mixed based gauge on the actual chart restrictions. Both frame sections 1 − εX and 1 − εY give 1 − εX⁻¹ in the common frame. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "D" => DualNumber k[X]
local notation "L" => LaurentPolynomial k
local notation "B" => DualNumber L
local notation "A" => Spec (CommRingCat.of D)
local notation "W" => Spec (CommRingCat.of B)
local notation "j" i => Spec.map (CommRingCat.ofHom (res k i))
local notation "Z" => space k
local notation "ι" i => chart k i
local notation "M" => ModuleCat.of D D
local notation "N" => ModuleCat.of B B

def frameSection : Sec (tilde M) ⊤ := numerator M ⊤ (step (-X : k[X])).val

theorem res_frame (i : Side.{u}) :
    (edge (res k i) (lineUnit (mixed k) i)).val.app (op ⊤) (frameSection k) =
      numerator N ⊤ (step (-T (-1))).val := by
  rw [frameSection, edge_num]
  apply congrArg (numerator N ⊤)
  have h : res k i (step (-X : k[X])).val =
      (step (Forms.chartRing k i (-X))).val := extend_step _ (map_one (Forms.chartRing k i)) _
  rw [h, map_neg]
  cases i
  · change (transition k (mixed k).data).val * (step (-toLaurent (X : k[X]))).val = _
    rw [mixed_transition, toLaurent_X, ← Units.val_mul, ← step_add]
    have e : T 1 - T (-1) + -T 1 = (-T (-1) : L) := by abel
    rw [e]
  · change 1 * (step (-LaurentPolynomial.invert (toLaurent (X : k[X])))).val = _
    rw [one_mul, toLaurent_X, LaurentPolynomial.invert_T]

theorem undo_frame (i : Side.{u}) :
    (scale (factor (undo k) i)).val.app (op ⊤) (frameSection k) = baseSection (k := k) := by
  have h : factor (undo k) i = (step (X : k[X])).val := by
    rw [factor, undo_unit]
    cases i <;> rfl
  rw [frameSection, scale_num, h, ← Units.val_mul, ← step_add, add_neg_cancel, step_zero]
  rfl

theorem read_mixed (i : Side.{u}) :
    (chartOp (mixed k) i).app ⊤ (baseSection (k := k)) =
      numerator M ⊤ (part i (tiny ((1,-1) : P))) := by
  rw [read_chart, coeff, mixed_forms]

theorem rational_transition :
    (edge (res ℚ Side.zero) (lineUnit (mixed ℚ) Side.zero)).val.app (op ⊤)
      (baseSection (k := ℚ)) =
      numerator (ModuleCat.of (DualNumber (LaurentPolynomial ℚ)) (DualNumber (LaurentPolynomial ℚ)))
        ⊤ (step (T 1 - T (-1))).val ∧ atOrigin ℚ (undo ℚ).val = 1 := by
  refine ⟨?_, (fixed_iff ℚ _).mpr (mixed_based ℚ)⟩
  rw [read_unit, mixed_transition]

end
end GLC1.ProjectiveLine.Effective
