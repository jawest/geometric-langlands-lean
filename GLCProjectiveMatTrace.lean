import GLCProjectiveMatBracket
import GLCProjectiveCupSign

/-! Trace detects the order of the two chart restrictions already on homogeneous cochains. The first input is not closed. This obstructs a strict traceless subcomplex closed under this bracket. -/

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

open LaurentPolynomial (T)

/-- X⁻¹ dlog X has coefficient X⁻² in the dX frame. -/
def inverseLog : C := (Cup.read k).symm (0,(0,0),T (-2))

theorem inverse_read : Cup.read k (inverseLog k) = (0,(0,0),T (-2)) :=
  (Cup.read k).apply_symm_apply _

theorem ordered : Cup.cup k (Cup.chartX k) (inverseLog k) = Cup.logForm k ∧
    Cup.cup k (inverseLog k) (Cup.chartX k) = 0 := by
  have r : Cup.right k (Polynomial.X,0) = 0 := map_zero (chartRing k Side.infinity)
  constructor <;> apply (Cup.read k).injective <;>
    simp only [Cup.read_cup, Cup.chartX_read, inverse_read, Cup.logForm_read, map_zero,
      Cup.multiply, Cup.left_X, r, zero_mul, mul_zero, zero_add, add_zero, sub_zero,
      ← LaurentPolynomial.T_add] <;> rfl

theorem ordered_residues :
    (Cup.coeff k (Cup.cup k (Cup.chartX k) (inverseLog k))).snd = 1 ∧
    (Cup.coeff k (Cup.cup k (inverseLog k) (Cup.chartX k))).snd = 0 := by
  rw [(ordered k).1, (ordered k).2, map_zero]
  exact ⟨residue_dlog k, rfl⟩

def cartan (x : C) : Cochains k := !![x,0;0,-x]

theorem traceless (x : C) : (cartan k x).trace = 0 := by
  rw [Matrix.trace_fin_two]
  exact add_neg_cancel x

theorem cartan_degree {m : ℕ} {x : C} (hx : Cup.Homogeneous k m x) :
    Degree k m (cartan k x) := by
  have z : Cup.Homogeneous k m 0 := by
    rw [Cup.Homogeneous, map_zero]
    exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have n := degree_smul k (-1) hx
  rw [neg_one_smul] at n
  intro i j
  fin_cases i <;> fin_cases j
  · exact hx
  · exact z
  · exact z
  · exact n

theorem test_degrees :
    Degree k 0 (cartan k (Cup.chartX k)) ∧ Degree k 2 (cartan k (inverseLog k)) := by
  constructor <;> apply cartan_degree
  · rw [Cup.Homogeneous, Cup.chartX_read]
    exact ⟨fun h => (h rfl).elim, fun _ => rfl, fun _ => rfl⟩
  · rw [Cup.Homogeneous, inverse_read]
    exact ⟨fun _ => rfl, fun _ => rfl, fun h => (h rfl).elim⟩

theorem trace_product (x y : C) :
    (star k (cartan k x) (cartan k y)).trace = Cup.cup k x y + Cup.cup k x y := by
  rw [Matrix.trace_fin_two, entry, entry]
  change Cup.cup k x y + Cup.cup k 0 0 + (Cup.cup k 0 0 + Cup.cup k (-x) (-y)) = _
  simp only [map_zero, LinearMap.zero_apply, map_neg, LinearMap.neg_apply, map_neg, neg_neg,
    add_zero, zero_add]

theorem obstruction :
    (Cup.coeff k (bracket k 0 2 (cartan k (Cup.chartX k)) (cartan k (inverseLog k))).trace).snd =
    2 := by
  rw [bracket, Nat.zero_mul, pow_zero, one_smul, Matrix.trace_sub]
  change (Cup.coeff k ((star k _ _).trace - (star k _ _).trace)).snd = _
  rw [trace_product, trace_product, (ordered k).1, (ordered k).2, zero_add, sub_zero, map_add]
  change DeRham.residue k (dlog k) + DeRham.residue k (dlog k) = _
  rw [residue_dlog, one_add_one_eq_two]

theorem trace_ne :
    (bracket ℚ 0 2 (cartan ℚ (Cup.chartX ℚ)) (cartan ℚ (inverseLog ℚ))).trace ≠ 0 := by
  intro h
  have e := obstruction ℚ
  rw [h, map_zero] at e
  exact (by decide : (0 : ℚ) ≠ 2) e

end
end GLC1.ProjectiveLine.MatCup
