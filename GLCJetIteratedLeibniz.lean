import GLCJetCommutingExtension
import Mathlib.Data.Nat.Choose.Sum

open Finset Function TrivSqZeroExt GLCJet.FramedCurvature.Framed
namespace GLCJet.FramedCurvature
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 175000

/-- Antidiagonal Leibniz formula for iterates of a derivation on a
commutative algebra. The antidiagonal argument is the multiplicative
analogue of Mathlib's LieDerivation.iterate_apply_lie. -/
theorem deriv_iterate_mul {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (δ : Derivation k R R) (n : ℕ) (a b : R) :
    (δ^[n]) (a*b) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((δ^[ij.1]) a * (δ^[ij.2]) b) := by
  have leibniz (x y : R) : δ (x*y) = x * δ y + δ x * y := by
    simpa only [smul_eq_mul, mul_comm y] using δ.leibniz x y
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := R)
      (fun i j => (δ^[i]) a * (δ^[j]) b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, leibniz,
      smul_add, sum_add_distrib, add_right_inj]
    refine sum_congr rfl fun ⟨i,j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

end
end GLCJet.FramedCurvature
