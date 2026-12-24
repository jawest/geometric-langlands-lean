import GLCJetExponential

open Algebra TensorProduct KaehlerDifferential GLCJet.SecondDiagonal
namespace GLCJet.ExponentialControl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
universe u
variable (A : Type u) [CommRing A] [Algebra ℚ A]

theorem difference_add (a b : A) :
    qDifference ℚ A (a+b) = qDifference ℚ A a + qDifference ℚ A b := by
  rw [qDifference, qDifference, qDifference, ← map_add]
  congr 1
  simp only [difference, tmul_add, add_tmul]
  abel

theorem difference_neg (a : A) :
    qDifference ℚ A (-a) = -qDifference ℚ A a := by
  rw [qDifference, qDifference, ← map_neg]
  congr 1
  simp only [difference, tmul_neg, neg_tmul]
  abel

theorem transport_add (a b : A) :
    transport A (a+b) = transport A a * transport A b := by
  unfold transport
  rw [difference_add]
  have h : Commute (qDifference ℚ A a) (qDifference ℚ A b) := mul_comm _ _
  exact IsNilpotent.exp_add_of_commute h ⟨3,difference_cube A a⟩ ⟨3,difference_cube A b⟩

theorem transport_neg (a : A) : transport A a * transport A (-a) = 1 := by
  unfold transport
  rw [difference_neg]
  exact transport_inverse A a

end
end GLCJet.ExponentialControl
