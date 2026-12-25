import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace GLCJet.DividedPower
set_option autoImplicit false
set_option warningAsError true

/-- Rational factorial weight for the divided iterate. -/
def weight (n : ℕ) : ℚ := (n.factorial : ℚ)⁻¹

theorem factorial_ne_zero (n : ℕ) : (n.factorial : ℚ) ≠ 0 := by
  exact_mod_cast Nat.factorial_ne_zero n

theorem weight_choose (i j : ℕ) :
    weight (i+j) * ((i+j).choose i : ℚ) = weight i * weight j := by
  have h : ((i+j).choose i : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) =
      ((i+j).factorial : ℚ) := by
    exact_mod_cast (show (i+j).choose i * i.factorial * j.factorial = (i+j).factorial by
      simpa only [Nat.add_comm j i, Nat.mul_assoc, Nat.mul_comm j.factorial i.factorial] using
        Nat.add_choose_mul_factorial_mul_factorial j i)
  unfold weight
  field_simp [factorial_ne_zero]
  simpa [mul_assoc] using h

@[simp] theorem weight_zero : weight 0 = 1 := by norm_num [weight]

theorem weight_compose (i j : ℕ) :
    weight i * weight j = ((i+j).choose i : ℚ) * weight (i+j) := by
  rw [← weight_choose, mul_comm]

end GLCJet.DividedPower
