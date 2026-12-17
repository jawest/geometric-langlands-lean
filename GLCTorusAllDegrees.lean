import GLCTorusAssembly

/-! # The graded algebra comparison for arbitrary total degrees -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

theorem zero_class (n : ℕ) : cl k (0 : Z k n) = 0 := map_zero _

theorem product_vanish (x : Z k m) (y : Z k n) (h : cl k x = 0 ∨ cl k y = 0) :
    cl k (cycleProduct k x y) = 0 := by
  have z (i : ℕ) : readZ k (0 : Z k i) = 0 := by rw [readZ, map_zero]; rfl
  rcases h with h|h
  · rw [independence k (h.trans (zero_class k m).symm) (rfl : cl k y = _), zero_iff,
      cycleProduct_read, z, product_zero]
    exact Or.inl rfl
  · rw [independence k (rfl : cl k x = _) (h.trans (zero_class k n).symm), zero_iff,
      cycleProduct_read, z, product_zero_right]
    exact Or.inl rfl

variable [CharZero k]

def component (m : ℕ) (x : Coh k m) : Graded k :=
  if h : m = 2*(m/2) then homogeneous k (regrade k h x) else 0

theorem component_even (x : H k n) :
    component k (2*n) x = homogeneous k x := by
  have reindex {i j : ℕ} (h : i=j) (v : H k i) :
      homogeneous k (n := j) (regrade k (congrArg (2*·) h) v) = homogeneous k v := by
    subst j; rfl
  have e : n = 2*n/2 := by omega
  rw [component, dif_pos (congrArg (2*·) e)]
  exact reindex e x

theorem component_zero (m : ℕ) : component k m 0 = 0 := by
  rcases show (∃ i, m=2*i) ∨ (∃ i, m=2*i+1) from by
    by_cases h : m=2*(m/2)
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨m/2, by omega⟩ with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [component_even]
    apply (presentation k).injective
    rw [presentation_homogeneous, map_zero, map_zero, map_zero]
  · rw [component, dif_neg (by omega)]

theorem component_regrade (e : m=n) (x : Coh k m) :
    component k n (regrade k e x) = component k m x := by subst n; rfl

theorem all_degrees (x : Z k m) (y : Z k n) :
    component k m (cl k x) * component k n (cl k y) =
      component k (m+n) (cl k (cycleProduct k x y)) := by
  by_cases a : ∃ i, m=2*i
  · obtain ⟨i,rfl⟩ := a
    by_cases b : ∃ j, n=2*j
    · obtain ⟨j,rfl⟩ := b
      rw [component_even, component_even, homogeneous_cocycles,
        ← component_even, component_regrade]
    · have e : n=2*(n/2)+1 := by have h : n ≠ 2*(n/2) := fun h => b ⟨_,h⟩; omega
      generalize n/2 = j at e
      subst n
      have h := laurent_odd_zero k (n := j) (cl k y)
      rw [product_vanish k x y (Or.inr h), h, component_zero, component_zero, mul_zero]
  · have e : m=2*(m/2)+1 := by have h : m ≠ 2*(m/2) := fun h => a ⟨_,h⟩; omega
    generalize m/2 = i at e
    subst m
    have h := laurent_odd_zero k (n := i) (cl k x)
    rw [product_vanish k x y (Or.inl h), h, component_zero, component_zero, zero_mul]

end
end GLCTorusAW
