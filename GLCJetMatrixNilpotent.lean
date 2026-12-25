import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Ideal.BigOperators

namespace GLCJet.OrdinaryTransport
section
set_option autoImplicit false
set_option warningAsError true

variable {R : Type*} [CommRing R] {m : Type*} [Fintype m] [DecidableEq m]

/-- An entrywise ideal bound raises with every matrix power. -/
theorem jet_matrix_pow_entries (I : Ideal R) (M : Matrix m m R)
    (h : ∀ i j, M i j ∈ I) (d : ℕ) (i j : m) : (M^d) i j ∈ I^d := by
  induction d generalizing i j with
  | zero => simp
  | succ d ih =>
    rw [pow_succ M, Matrix.mul_apply, pow_succ I]
    exact Ideal.sum_mem _ (fun k _ => Ideal.mul_mem_mul (ih i k) (h k j))

/-- An identity matrix plus entries in the difference ideal reduces to a
unit in every finite infinitesimal quotient. -/
theorem jet_matrix_one_add_isUnit (I : Ideal R) (M : Matrix m m R)
    (h : ∀ i j, M i j ∈ I) (n : ℕ) :
    IsUnit (1 + (Ideal.Quotient.mk (I^(n+1))).mapMatrix M) := by
  apply IsNilpotent.isUnit_one_add
  use n+1
  rw [← map_pow]
  ext i j
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (jet_matrix_pow_entries I M h _ i j)

end
end GLCJet.OrdinaryTransport
