import GLCSecondJetsFaces
import Mathlib.RingTheory.Nilpotent.Exp

open Algebra TensorProduct KaehlerDifferential GLCJet.SecondDiagonal
namespace GLCJet.ExponentialControl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
universe v
variable (A : Type v) [CommRing A] [Algebra ℚ A]

theorem difference_mem (a : A) : difference ℚ A a ∈ KaehlerDifferential.ideal ℚ A := by
  change Algebra.TensorProduct.lmul' (S := A) ℚ (difference ℚ A a) = 0
  simp [difference]

theorem difference_cube (a : A) : (qDifference ℚ A a) ^ 3 = 0 := by
  rw [qDifference, ← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (difference_mem A a) 3)

theorem edge_cube (f : SecondParts ℚ A →+* TripleParts ℚ A) (a : A) :
    (f (qDifference ℚ A a)) ^ 3 = 0 := by rw [← map_pow, difference_cube, map_zero]

/-- Positive signed frame transport on the actual second infinitesimal diagonal. -/
def transport (a : A) : SecondParts ℚ A := IsNilpotent.exp (qDifference ℚ A a)

theorem transport_unit (a : A) : IsUnit (transport A a) :=
  IsNilpotent.isUnit_exp ⟨3,difference_cube A a⟩

theorem transport_inverse (a : A) :
    transport A a * IsNilpotent.exp (-qDifference ℚ A a) = 1 :=
  IsNilpotent.exp_mul_exp_neg_self ⟨3,difference_cube A a⟩

theorem transport_cocycle (a : A) :
    quotient02 ℚ A (transport A a) =
      quotient01 ℚ A (transport A a) * quotient12 ℚ A (transport A a) := by
  unfold transport
  have h : IsNilpotent (qDifference ℚ A a) := ⟨3, difference_cube A a⟩
  rw [IsNilpotent.map_exp h, IsNilpotent.map_exp h, IsNilpotent.map_exp h,
    long_difference]
  let x : TripleParts ℚ A := quotient01 ℚ A (qDifference ℚ A a)
  let y : TripleParts ℚ A := quotient12 ℚ A (qDifference ℚ A a)
  have hxy : Commute x y := mul_comm x y
  exact IsNilpotent.exp_add_of_commute hxy
    ⟨3,edge_cube A (quotient01 ℚ A) a⟩ ⟨3,edge_cube A (quotient12 ℚ A) a⟩

theorem transport_param (lam mu : ℚ) (a : A) :
    IsNilpotent.exp ((lam + mu) • qDifference ℚ A a) =
      IsNilpotent.exp (lam • qDifference ℚ A a) * IsNilpotent.exp (mu • qDifference ℚ A a) := by
  have h (c : ℚ) : (c • qDifference ℚ A a)^3 = 0 := by
    rw [Algebra.smul_def, mul_pow, difference_cube, mul_zero]
  rw [add_smul, IsNilpotent.exp_add_of_commute (by exact mul_comm _ _) ⟨3,h lam⟩ ⟨3,h mu⟩]

end
end GLCJet.ExponentialControl
