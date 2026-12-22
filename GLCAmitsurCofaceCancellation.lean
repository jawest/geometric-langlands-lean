import GLCAmitsurAllDegrees

/-! Pair the two halves of a signed coface double sum, without
dividing by two. -/
open scoped BigOperators
namespace GLCAmitsurCofaceCancellation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

theorem cancelPairs {G : Type*} [AddCommGroup G] (n : ℕ)
    (g : Fin (n+1) × Fin (n+2) → G)
    (h : ∀ i j : Fin (n+1), i ≤ j → g (i,j.succ) = -g (j,i.castSucc)) :
    (∑ x, g x) = 0 := by
  classical
  let s := (Finset.univ : Finset (Fin (n+1) × Fin (n+2))).filter (fun x => x.1.val < x.2.val)
  let t := (Finset.univ : Finset (Fin (n+1) × Fin (n+2))).filter (fun x => ¬ x.1.val < x.2.val)
  have hs {x} (hx : x ∈ s) : x.1.val < x.2.val := (Finset.mem_filter.mp hx).2
  have ht {x} (hx : x ∈ t) : x.2.val ≤ x.1.val :=
    Nat.le_of_not_gt (Finset.mem_filter.mp hx).2
  let sub (x) (hx : x ∈ s) : Fin (n+1) := ⟨x.2.val-1, by have := x.2.isLt; have := hs hx; omega⟩
  let lift (x) (hx : x ∈ t) : Fin (n+1) := ⟨x.2.val, lt_of_le_of_lt (ht hx) x.1.isLt⟩
  have hsum : ∑ x ∈ s, g x = ∑ x ∈ t, -g x := by
    refine Finset.sum_bij' (fun x hx => (sub x hx, x.1.castSucc))
      (fun x hx => (lift x hx, x.1.succ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change ¬ x.2.val-1 < x.1.val
      have := hs hx
      omega
    · intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change x.2.val < x.1.val+1
      have := ht hx
      omega
    · intro x hx
      apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        change x.2.val-1+1 = x.2.val
        have := hs hx
        omega
    · intro x hx
      apply Prod.ext
      · apply Fin.ext
        change x.1.val+1-1 = x.1.val
        omega
      · apply Fin.ext
        rfl
    · intro x hx
      have hi : x.1 ≤ sub x hx := by
        change x.1.val ≤ x.2.val-1
        have := hs hx
        omega
      have hj : (sub x hx).succ = x.2 := by
        apply Fin.ext
        change x.2.val-1+1 = x.2.val
        have := hs hx
        omega
      simpa only [hj] using h x.1 (sub x hx) hi
  have split : (∑ x ∈ s, g x) + (∑ x ∈ t, g x) = ∑ x, g x :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← split, hsum, Finset.sum_neg_distrib, neg_add_cancel]

end
end GLCAmitsurCofaceCancellation
