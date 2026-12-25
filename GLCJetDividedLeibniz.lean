import GLCJetFactorialWeights
import GLCJetCovariantLeibniz
import Mathlib.Tactic.Ring

open Finset Function
namespace GLCJet.DividedPower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {R : Type*} [CommRing R] [Algebra ℚ R]

def iterate (D : Derivation ℚ R R) (n : ℕ) (a : R) : R :=
  weight n • ((D : R → R)^[n]) a

@[simp] theorem iterate_zero (D : Derivation ℚ R R) (a : R) :
    iterate D 0 a = a := by
  simp [iterate, Function.iterate_zero]

theorem iterate_mul (D : Derivation ℚ R R) (n : ℕ) (a b : R) :
    iterate D n (a*b) =
      ∑ ij ∈ antidiagonal n, iterate D ij.1 a * iterate D ij.2 b := by
  unfold iterate
  rw [FramedCurvature.deriv_iterate_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  have hn := Finset.mem_antidiagonal.mp hij
  subst n
  have h := congrArg (algebraMap ℚ R) (weight_choose i j)
  rw [map_mul, map_mul, map_natCast] at h
  simp only [Algebra.smul_def, nsmul_eq_mul]
  rw [← mul_assoc]
  change (algebraMap ℚ R (weight (i+j)) * (((i+j).choose i : ℕ) : R) *
    (((D : R → R)^[i]) a * ((D : R → R)^[j]) b)) = _
  rw [h]
  ring

theorem iterate_compose (D : Derivation ℚ R R) (i j : ℕ) (a : R) :
    iterate D i (iterate D j a) = ((i+j).choose i : ℚ) • iterate D (i+j) a := by
  unfold iterate
  have h : ∀ (n : ℕ) (q : ℚ) (x : R),
      ((D : R → R)^[n]) (q • x) = q • ((D : R → R)^[n]) x := by
    intro n q x
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact D.toLinearMap.map_smul q _
  rw [h, smul_smul, smul_smul, weight_compose, Function.iterate_add_apply]

end
end GLCJet.DividedPower
