import GLCFirstJetsSplit
import Mathlib.RingTheory.Kaehler.Polynomial

open Algebra KaehlerDifferential
open scoped GLCJet.Diagonal
namespace GLCJet.Diagonal.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

local notation "P" => MvPolynomial (Fin 2) ℚ
local notation "x" => (MvPolynomial.X 0 : P)
local notation "E" => splitEquiv ℚ P

theorem coordinate :
    (mvPolynomialBasis ℚ (Fin 2)).repr
      ((E).symm (right ℚ P x - left ℚ P x)).snd 0 = 1 := by
  rw [(E).symm.map_sub, ← splitEquiv_right ℚ P x, ← splitEquiv_left ℚ P x]
  simp

theorem chart_maps_distinct : right ℚ P x ≠ left ℚ P x := by
  intro h
  have w := coordinate
  rw [h, sub_self, (E).symm.map_zero] at w
  simp at w

end
end GLCJet.Diagonal.Test
