import GLCJetMultiProduct
import GLCJetMultiTest

namespace GLCJet.MultiParts
open MvPolynomial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1500
set_option synthInstance.maxHeartbeats 150000
local notation "S" => Fin 2
local notation "B" => MvPolynomial S ℚ
local notation "E" => TripleChart.edgeJet ℚ B 2
attribute [local instance] triple

/-- First coordinate along 01, second coordinate along 21.
The second edge runs backwards, so the mixed coefficient is negative. -/
theorem signed_triple :
    mixed ℚ S 2 (Finsupp.single 0 1) (Finsupp.single 1 1)
      (by rw [Finsupp.degree_single,Finsupp.degree_single])
      (E 0 1 (delta ℚ S 2 0) * E 2 1 (delta ℚ S 2 1)) = -1 := by
  have reverse : E 2 1 (delta ℚ S 2 1) = -E 1 2 (delta ℚ S 2 1) := by
    rw [delta,map_sub,map_sub,TripleChart.edgeJet_right,TripleChart.edgeJet_left,
      TripleChart.edgeJet_right,TripleChart.edgeJet_left,neg_sub]
  have one (i : S) : word ℚ S 2 (Finsupp.single i 1) = delta ℚ S 2 i := by
    rw [word,Finsupp.prod_single_index (by simp),pow_one]
  rw [reverse,mul_neg,map_neg,← one,← one,mixed_word,if_pos ⟨rfl,rfl⟩]

end
end GLCJet.MultiParts
