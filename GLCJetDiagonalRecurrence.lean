import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Module.Rat
import GLCJetSquareDivided
import Mathlib.Data.Nat.Choose.Sum

/-! A divided recurrence for an ordered convolution. -/
open Finset
namespace GLCJet.Translation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
variable {V : Type*} [AddCommGroup V]

theorem diagonal_step (f : ℕ → ℕ → V) (n : ℕ) :
    (n+1) • (∑ p ∈ antidiagonal n.succ, f p.1 p.2) =
    ∑ p ∈ antidiagonal n,
      ((p.1+1) • f (p.1+1) p.2 + (p.2+1) • f p.1 (p.2+1)) := by
  have e : (n+1) • (∑ p ∈ antidiagonal n.succ, f p.1 p.2) =
      (∑ p ∈ antidiagonal n.succ, p.1 • f p.1 p.2) +
      ∑ p ∈ antidiagonal n.succ, p.2 • f p.1 p.2 := by
    rw [smul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    rw [← add_smul,mem_antidiagonal.mp hp]
  rw [e,Finset.Nat.sum_antidiagonal_succ,Finset.Nat.sum_antidiagonal_succ'
    (f := fun p => p.2 • f p.1 p.2),sum_add_distrib]
  simp

theorem cancel [Module ℚ V] {x y : V} {n : ℕ}
    (e : (n+1) • x = (n+1) • y) : x = y := by
  have h : ((n+1:ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [← Nat.cast_smul_eq_nsmul ℚ,← Nat.cast_smul_eq_nsmul ℚ] at e
  exact (smul_right_injective V h) e

/-- The two ordered factors need only satisfy the displayed differentiated product rule. -/
theorem convolution [Module ℚ V] (D : V →+ V) (f : ℕ → ℕ → V) (g : ℕ → V)
    (h : ∀ i j, D (f i j) = (i+1) • f (i+1) j + (j+1) • f i (j+1))
    (h0 : g 0 = f 0 0)
    (hg : ∀ n, D (g n) = (n+1) • g (n+1)) (n : ℕ) :
    (∑ p ∈ antidiagonal n, f p.1 p.2) = g n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    apply cancel (n := n)
    rw [diagonal_step,← hg,← ih,map_sum]
    exact sum_congr rfl fun p _ => (h p.1 p.2).symm

/-- Translating the initial index gives precisely the binomial multiplicity. -/
theorem translated_step (D : V →+ V) (A : ℕ → V)
    (h : ∀ r, D (A r) = (r+1) • A (r+1)) (i j : ℕ) :
    D ((i+j).choose i • A (i+j)) =
      (i+1) • ((i+1+j).choose (i+1) • A (i+1+j)) := by
  rw [map_nsmul,h,smul_smul,smul_smul,show i+1+j = i+j+1 by omega,
    Nat.mul_comm _ (i+j+1), Nat.succ_mul_choose_eq, Nat.mul_comm (i+1)]
end
end GLCJet.Translation
