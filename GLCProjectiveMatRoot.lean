import GLCProjectiveMatContract
import GLCProjectiveMatExamples

/-! The strict kernel still contains degree-zero cochains, but it has no nonzero degree-zero cycles. The external group acts on the surviving residue matrices. -/

namespace GLC1.ProjectiveLine.MatCup
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 750000

open TwoChart Forms Cech DeRham Sections
variable (k : Type u) [Field k]
local notation "H" => TrivSqZeroExt k k
local notation "C" => Cup.Cochains k

theorem scalar_degree (x : Mat k) : Degree k 0 (sectionMap k x) := by
  intro i j
  rw [section_apply, inc_entry, Cup.Homogeneous, Cup.read_modes]
  refine ⟨fun h => (h rfl).elim, fun _ => rfl, fun _ => ?_⟩
  change algebraMap k (LaurentPolynomial k) 0 * _ = 0
  rw [map_zero, zero_mul]

theorem log_degree (x : Mat k) : Degree k 2 (logMatrix k x) := by
  intro i j
  rw [logMatrix, inc_entry, Cup.Homogeneous, Cup.read_modes]
  exact ⟨fun _ => map_zero _, fun _ => rfl, fun h => (h rfl).elim⟩

/-- Among cycles the degree-zero kernel vanishes. There are nonclosed based functions. -/
theorem degree_zero_kernel (x : Cochains k) (hx : Degree k 0 x)
    (h : evaluate k x = 0) (e : d k x = 0) : x = 0 := by
  have ce : coeff k x = 0 := by
    apply Matrix.ext
    intro i j
    refine TrivSqZeroExt.ext (congrArg (fun a => a i j) h) ?_
    have q : (Cup.read k (x i j)).2.2 = 0 := (hx i j).2.2 (by decide)
    have z : (x i j).2.2 = 0 :=
      (overlapCoordinate k).injective (q.trans (map_zero _).symm)
    change DeRham.residue k (x i j).2.2 = 0
    rw [z, map_zero]
  have l : lower k x = 0 := by
    apply Matrix.ext
    intro i j
    have q : (Cup.read k (x i j)).2.1 = 0 := (hx i j).2.1 (by decide)
    have f : (x i j).2.1 = 0 :=
      ((overlapCoordinate k).prodCongr (Cup.charts k)).injective (q.trans (map_zero _).symm)
    have z : (x i j).2.2 = 0 :=
      (overlapCoordinate k).injective (((hx i j).2.2 (by decide)).trans (map_zero _).symm)
    change (Rigid.hOne k (x i j).2.1, Rigid.hTwo k (x i j).2.2, (0 : Intersection k)) = 0
    rw [f, z, map_zero, map_zero]
    rfl
  have r := retract k x
  rw [e, l, ce, map_zero, map_zero, map_zero, add_zero, add_zero] at r
  exact r

theorem exclude_H : sectionMap ℚ diagH ∉ strictKernel ℚ := by
  intro h
  have e := (split ℚ diagH).symm.trans (LinearMap.mem_ker.mp h)
  exact one_ne_zero (congrArg (fun a : Mat ℚ => a 0 0) e : (1 : ℚ) = 0)

theorem upper_ne : logMatrix ℚ upper ≠ 0 := by
  intro h
  have e := congrArg (coeff ℚ) h
  rw [logMatrix, coeff_include, map_zero] at e
  exact one_ne_zero (congrArg (fun a : Modes ℚ => (a 0 1).snd) e : (1 : ℚ) = 0)

end
end GLC1.ProjectiveLine.MatCup
