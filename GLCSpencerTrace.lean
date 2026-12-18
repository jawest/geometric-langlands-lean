import GLCSpencerResolution
import GLCSpencerCoordinates
import GLCLaurentTranspose
import GLCProjectiveLineCech

/-! Residue is the exact obstruction to a chart difference modulo the image of right multiplication by ∂. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k
open GLC1.ProjectiveLine.Cech

def trace (H : B) : k := evalL k H (-1)

def pole := mulL k (T (-1))

theorem trace_pole : trace k (pole k) = 1 := by
  rw [trace,pole,eval_mulL,T_apply,if_pos rfl]

theorem eval_sub (H J : B) : evalL k (H-J) = evalL k H - evalL k J := rfl

theorem trace_add (H J : B) : trace k (H+J) = trace k H + trace k J := by
  rw [trace,map_add]
  rfl

theorem trace_right (J : B) : trace k (J * dL k) = 0 := by
  change J.val (evalL k (dL k)) (-1) = 0
  rw [eval_dL,map_zero]
  rfl

theorem trace_left (J : B) : trace k (dL k * J) = 0 :=
  residue_deriv k (evalL k J)

variable [CharZero k]

def chartDifference (F G : A) : B := restrict k F - infinityCorrection k G

/-- In the signed −dY convention the infinity coefficient is negated. -/
theorem read_difference (F G : A) :
    evalL k (chartDifference k F G) = difference k (-2) (evalP k F, -evalP k G) := by
  rw [chartDifference,eval_sub,eval_restrict,infinity_read,difference_apply,
    map_neg,map_neg,neg_mul,neg_mul,mul_comm (T (-2))]

theorem trace_difference (F G : A) : trace k (chartDifference k F G) = 0 := by
  rw [trace,read_difference]
  exact congrFun (window_difference k (-2) (evalP k F,-evalP k G))
    ⟨-1,by constructor <;> decide⟩

/-- Even allowing overlap corrections from either side of ∂, the residue
obstruction survives. -/
theorem trace_boundary (F G : A) (S J : B) :
    trace k (chartDifference k F G + dL k * S + J * dL k) = 0 := by
  rw [trace_add,trace_add,trace_difference,trace_left,trace_right,add_zero,add_zero]

theorem pole_obstructed (F G : A) (S J : B) :
    pole k ≠ chartDifference k F G + dL k * S + J * dL k := by
  intro e
  have h := trace_pole k
  rw [e,trace_boundary] at h
  exact zero_ne_one h

/-- Conversely, a zero residue is already a chart difference modulo
the image of the Spencer differential. -/
theorem trace_iff (H : B) :
    trace k H = 0 ↔ ∃ (F G : A) (J : B), H = chartDifference k F G + J * dL k := by
  constructor
  · intro h
    have e : evalL k H ∈ LinearMap.range (difference k (-2)) := by
      rw [range_difference, LinearMap.mem_ker]
      funext i
      have hi : i.val = -1 := by
        have hi := i.property
        rw [Set.mem_Ioo] at hi
        omega
      change evalL k H i.val = 0
      rw [hi]
      exact h
    obtain ⟨⟨p,q⟩,he⟩ := e
    have hz : evalL k (H - chartDifference k (mulP k p) (mulP k (-q))) = 0 := by
      rw [eval_sub, read_difference,eval_mulP,eval_mulP,neg_neg,he,sub_self]
    obtain ⟨J,hJ⟩ := (exact_L k _).mp hz
    exact ⟨_,_,J,(sub_eq_iff_eq_add'.mp hJ.symm)⟩
  · rintro ⟨F,G,J,rfl⟩
    rw [trace_add,trace_difference,trace_right,add_zero]

end
end GLCSpencer
