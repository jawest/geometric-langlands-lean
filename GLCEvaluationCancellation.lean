import GLCEvaluationSign
import Mathlib.Algebra.Module.NatInt

/-! Universal cancellation once the actual tensor differentials are read on generators. -/
namespace GLCEvaluationCancellation
open GLCEvaluationSign
universe u
set_option autoImplicit false
set_option warningAsError true
variable {M : Type u} [AddCommGroup M]

theorem interior (n p : ℕ) (horizontalTerm verticalTerm : M) :
    sign (n+1) (p+1) • (horizontalTerm + (-1 : ℤ)^(p+1) • verticalTerm) +
      (-1 : ℤ)^n • (sign n p • horizontalTerm) =
        sign n (p+1) • verticalTerm := by
  rw [smul_add, smul_smul, smul_smul, vertical, horizontal]
  simp only [neg_smul]
  rw [add_right_comm, neg_add_cancel, zero_add]

/-- At the negative-to-zero crossing the two horizontal terms still
cancel; there is no vertical coordinate in the source. -/
theorem bottom (n p : ℕ) (horizontalTerm : M) :
    sign (n+1) (p+1) • horizontalTerm +
      (-1 : ℤ)^n • (sign n p • horizontalTerm) = 0 := by
  rw [smul_smul, horizontal, neg_smul, neg_add_cancel]

end GLCEvaluationCancellation
