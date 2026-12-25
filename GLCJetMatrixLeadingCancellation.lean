import GLCJetCocycleLeadingDifference
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing

open Matrix
namespace GLCJet.CoefficientJet
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- A matrix product of an order-m error and an order-n error is
entrywise of order m+n. -/
theorem matrix_mul_entries_in_pow (J : Ideal R) (m n : ℕ) (P Q : Matrix ι ι R)
    (hP : ∀ i j, P i j ∈ J^m) (hQ : ∀ i j, Q i j ∈ J^n) (i j : ι) :
    (P * Q) i j ∈ J^(m+n) := by
  rw [Matrix.mul_apply, pow_add]
  exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_mul (hP i k) (hQ k j))

/-- After normalizing both cocycles at the diagonal, comparing products
of the two short-edge matrices is additive in the leading difference.
The statement preserves the order of the matrix factors. -/
theorem matrix_cocycle_leading_cancellation (J : Ideal R) (n : ℕ)
    (P01 P12 Q01 Q12 : Matrix ι ι R)
    (hP12 : ∀ i j, (P12 - 1) i j ∈ J)
    (hQ01 : ∀ i j, (Q01 - 1) i j ∈ J)
    (h01 : ∀ i j, (P01 - Q01) i j ∈ J^n)
    (h12 : ∀ i j, (P12 - Q12) i j ∈ J^n)
    (i j : ι) :
    ((P01*P12 - Q01*Q12) - ((P01-Q01) + (P12-Q12))) i j ∈ J^(n+1) := by
  have e : P01*P12 - Q01*Q12 - ((P01-Q01) + (P12-Q12)) =
      (P01-Q01)*(P12-1) + (Q01-1)*(P12-Q12) := by noncomm_ring
  have hL : ∀ i j, (P12 - 1) i j ∈ J^1 := by simpa using hP12
  have hR : ∀ i j, (Q01 - 1) i j ∈ J^1 := by simpa using hQ01
  rw [e, Matrix.add_apply]
  exact Ideal.add_mem _
    (matrix_mul_entries_in_pow J n 1 _ _ h01 hL i j)
    (by simpa only [Nat.add_comm 1 n] using matrix_mul_entries_in_pow J 1 n _ _ hR h12 i j)

end
end GLCJet.CoefficientJet
