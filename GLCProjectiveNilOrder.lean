import GLCProjectiveWeightRules
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Nilpotent.Basic

/-! The coefficient filtration on Laurent polynomials. Convolution sends orders i and j to order i + j over any commutative ring. -/

namespace GLC1.ProjectiveLine.NilGauge
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial Weight
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]
local notation "L" => LaurentPolynomial R

def Small (I : Ideal R) (x : L) : Prop := ∀ n : ℤ, x n ∈ I

variable {I J : Ideal R} {x y : LaurentPolynomial R}

theorem Small.weaken (h : Small I x) (e : I ≤ J) : Small J x :=
  fun n => e (h n)

theorem small_zero : Small I (0 : L) := fun _ => I.zero_mem

theorem Small.add (h : Small I x) (h' : Small I y) : Small I (x + y) :=
  fun n => I.add_mem (h n) (h' n)

theorem Small.mul (h : Small I x) (h' : Small J y) : Small (I * J) (x * y) := by
  intro n
  rw [AddMonoidAlgebra.mul_apply]
  unfold Finsupp.sum
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  dsimp only
  split
  · exact Ideal.mul_mem_mul (h a) (h' b)
  · exact (I * J).zero_mem

theorem Small.times (h : Small I x) (z : L) : Small I (x * z) :=
  (h.mul (show Small ⊤ z from fun _ => trivial)).weaken Ideal.mul_le_right

theorem Small.reflect (h : Small I x) : Small I (invert x) := by
  intro n
  rw [LaurentPolynomial.invert_apply]
  exact h _

theorem Small.pow (h : Small I x) (n : ℕ) : Small (I ^ n) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact fun _ => trivial
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem Small.vanish (h : Small (0 : Ideal R) x) : x = 0 :=
  LaurentPolynomial.ext fun n => Ideal.mem_bot.mp (h n)

theorem Small.nil (h : Small I x) (e : IsNilpotent I) : IsNilpotent x := by
  obtain ⟨n, hn⟩ := e
  have a := h.pow n
  rw [hn] at a
  exact ⟨n, a.vanish⟩

theorem small_chart {p : R[X]} (h : ∀ n, p.coeff n ∈ I) : Small I p.toLaurent := by
  intro n
  by_cases hn : n < 0
  · rw [neg_coeff R p hn]
    exact I.zero_mem
  · rw [← Int.toNat_of_nonneg (le_of_not_gt hn), nat_coeff]
    exact h _

theorem chart_nil {p : R[X]} (h : Small I p.toLaurent) (e : IsNilpotent I) :
    IsNilpotent p := by
  obtain ⟨n, hn⟩ := h.nil e
  refine ⟨n, toLaurent_injective ?_⟩
  rw [map_pow, hn, map_zero]

theorem Small.combine (h : Small I (x - 1)) (h' : Small I (y - 1)) :
    Small I (x*y - 1) := by
  rw [show x*y - 1 = (x-1)*y + (y-1) by ring]
  exact (h.times _).add h'

end
end GLC1.ProjectiveLine.NilGauge
