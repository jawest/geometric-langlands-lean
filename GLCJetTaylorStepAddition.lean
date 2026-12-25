import GLCJetFiniteConvolution
import Mathlib.Data.Nat.Choose.Sum

open Finset
namespace GLCJet.OrdinaryTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000

variable {R : Type*} [CommRing R]

/-- The binomial expansion of a finite divided series, with both steps
in a common nilpotent ideal. Terms at or above the cutoff vanish. -/
theorem finiteSeries_step_addition (N : ℕ) (x y : R)
    (kill : ∀ i j : ℕ, N ≤ i+j → x^i * y^j = 0) (f : ℕ → R) :
    finiteSeries N (x+y) f =
      ∑ i ∈ range N, ∑ j ∈ range N, ((i+j).choose i : R) * f (i+j) * (x^i*y^j) := by
  let box := range N ×ˢ range N
  let deg : ℕ × ℕ → ℕ := fun p => p.1+p.2
  let g : ℕ × ℕ → R := fun p => ((deg p).choose p.1 : R) * f (deg p) * (x^p.1*y^p.2)
  have fiber (d : ℕ) (h : d ∈ range N) :
      (box.filter (fun p => deg p = d)) = antidiagonal d := by
    ext p
    simp only [box,deg,mem_filter,mem_product,mem_range,mem_antidiagonal] at h ⊢
    omega
  calc
    finiteSeries N (x+y) f = ∑ d ∈ range N, ∑ p ∈ box.filter (fun p => deg p = d), g p := by
      unfold finiteSeries
      apply sum_congr rfl
      intro d hd
      rw [fiber d hd, (Commute.all x y).add_pow', Finset.mul_sum]
      apply sum_congr rfl
      intro p hp
      simp only [g,deg,mem_antidiagonal.mp hp,nsmul_eq_mul]
      ring
    _ = ∑ p ∈ box.filter (fun p => deg p ∈ range N), g p :=
      sum_fiberwise_eq_sum_filter box (range N) deg g
    _ = ∑ p ∈ box, g p := by
      apply sum_subset (filter_subset _ _)
      intro p hp h
      simp only [mem_filter,hp,true_and,mem_range,not_lt] at h
      unfold g
      rw [kill p.1 p.2 h, mul_zero]
    _ = _ := by
      dsimp only [box]
      rw [sum_product]

theorem rectangular_step_addition (N : ℕ) (x y s t : R)
    (hx : ∀ i k : ℕ, N ≤ i+k → x^i*s^k = 0)
    (hy : ∀ j l : ℕ, N ≤ j+l → y^j*t^l = 0)
    (f : ℕ → ℕ → R) :
    rectangular N (x+s) (y+t) f =
      ∑ j ∈ range N, ∑ l ∈ range N, ∑ i ∈ range N, ∑ k ∈ range N,
        ((i+k).choose i : R) * ((j+l).choose j : R) * f (i+k) (j+l) *
          (x^i*y^j) * (s^k*t^l) := by
  unfold rectangular
  rw [finiteSeries_step_addition N y t hy]
  simp_rw [finiteSeries_step_addition N x s hx, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

end GLCJet.OrdinaryTransport
