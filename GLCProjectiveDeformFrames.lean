import GLCProjectiveDeformGauge
import GLC1Torus

/-! First-order equations in the dual numbers of the chart and overlap rings. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Linearized
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TwoChart Sections Cech DeRham
variable (k : Type u) [Field k]

open TrivSqZeroExt Polynomial LaurentPolynomial KaehlerDifferential

section
variable {R : Type u} [CommRing R]

def frameUnit (a : R) : (DualNumber R)ˣ :=
  (GLC1.Torus.tangentEquiv (fun _ : Unit => a)).val ()

def infinitesimal (a : R) : DualNumber R := (0,a)

theorem frame_product (a b u : R) :
    frameUnit a * frameUnit u * (frameUnit b)⁻¹ = frameUnit (u + (a - b)) := by
  apply Units.ext
  rw [show (frameUnit b)⁻¹ = frameUnit (-b) from Units.ext rfl, Units.val_mul,Units.val_mul]
  apply TrivSqZeroExt.ext <;>
    simp [frameUnit, GLC1.Torus.tangentEquiv, DualNumber.snd_mul, sub_eq_add_neg,
      add_assoc, add_comm, add_left_comm]

/-- In a common form frame, the coefficient of the differential of
1 + εu relative to the dual numbers is ε du. -/
theorem horizontal_iff (a b u du : R) :
    infinitesimal a * (frameUnit u).val =
    infinitesimal du + (frameUnit u).val * infinitesimal b ↔ a - b = du := by
  constructor
  · intro h
    have e := congrArg TrivSqZeroExt.snd h
    simpa [frameUnit, GLC1.Torus.tangentEquiv, infinitesimal, DualNumber.snd_mul,sub_eq_iff_eq_add] using e
  · intro h
    apply TrivSqZeroExt.ext <;> simp [frameUnit, GLC1.Torus.tangentEquiv, infinitesimal, DualNumber.snd_mul, sub_eq_iff_eq_add.mp h]
end

theorem chart_change (i : Side.{u}) (a g : Chart k i) :
    infinitesimal (coordinate k i (a + localD k i g)) * (frameUnit (coordinate k i g)).val =
    infinitesimal (Forms.frame k i (D k k[X] (coordinate k i g))) +
      (frameUnit (coordinate k i g)).val * infinitesimal (coordinate k i a) := by
  rw [horizontal_iff, map_add, localD_apply, add_sub_cancel_left]

theorem transition_change (s : Variations k) (g : Pairs k) :
    frameUnit ((coordinate k Side.zero g.1).toLaurent) *
      frameUnit (overlapCoordinate k s.2) *
      (frameUnit (invert (coordinate k Side.infinity g.2).toLaurent))⁻¹ =
    frameUnit (overlapCoordinate k (s + gauge k g).2) := by
  rw [frame_product, Prod.snd_add, map_add, gauge_apply]
  simp only [compare_difference,difference_apply,T_zero,mul_one]

theorem transition_horizontal (s : Variations k) :
    defect k s = 0 ↔
      infinitesimal (coordinate k Side.zero s.1.1).toLaurent *
        (frameUnit (overlapCoordinate k s.2)).val =
      infinitesimal (Forms.laurentFrame k (D k (LaurentPolynomial k) (overlapCoordinate k s.2))) +
        (frameUnit (overlapCoordinate k s.2)).val *
          infinitesimal (invert (coordinate k Side.infinity s.1.2).toLaurent * T (-2)) := by
  rw [horizontal, ← (overlapCoordinate k).injective.eq_iff, compare_difference,
    difference_apply, overlapD_apply, horizontal_iff]

end
end GLC1.ProjectiveLine.Linearized
