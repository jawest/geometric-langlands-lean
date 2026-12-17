import GLCTorusClean

/-! # The product of normalized arrays is already normalized -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

theorem expand_shrink_point (x : Piece k p q)
    (hx : ∀ {i : ℕ} (f : ⦋p⦌ ⟶ ⦋i⦌), ¬ Mono f → act k f x.val = 0) :
    expand k (shrink k (point p q x)) = point p q x := by
  funext i j
  rw [expand, shrink, along_apply, along_apply]
  by_cases h : p ≠ i ∨ q ≠ j
  · rw [point_ne _ h, map_zero, map_zero]
  push_neg at h
  obtain ⟨rfl,rfl⟩ := h
  rw [point_eq]
  have a := congrArg (fun t : U k ⟶ U k => ((t.f p).f q).hom x) (split (deRhamNerve k)).ri
  refine a.trans ?_
  cases p with
  | zero => rfl
  | succ p =>
    apply restore
    intro i
    apply hx
    rw [SimplexCategory.mono_iff_injective]
    intro h
    exact (Fin.ne_of_lt (Fin.castSucc_lt_succ i)) (h (by
      change i.predAbove i.castSucc = i.predAbove i.succ
      rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]))

theorem restore_pair (x y : Grid (L k)) (p q r s : ℕ) :
    expand k (shrink k (pair k p q r s (expand k x p q) (expand k y r s))) =
      pair k p q r s (expand k x p q) (expand k y r s) := by
  apply expand_shrink_point
  intro i f hf
  rw [wedge_val, block, map_zsmul, map_mul, act_comp, act_comp]
  have common {w : ℕ} (u : p+r=w) (f : ⦋w⦌ ⟶ ⦋i⦌) (hf : ¬ Mono f) :
      ¬ Mono (AlexanderWhitney.front u ≫ f) ∨ ¬ Mono (AlexanderWhitney.back u ≫ f) := by
    rw [SimplexCategory.mono_iff_injective] at hf
    cases w with
    | zero =>
      exfalso
      apply hf
      intro a b _
      exact Subsingleton.elim (α := Fin 1) a b
    | succ d =>
      obtain ⟨j,z,rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective f hf
      rw [← assoc, ← assoc]
      rcases AlexanderWhitney.cut_nonmono u j with h|h
      · exact Or.inl (fun hz => h (mono_of_mono _ z))
      · exact Or.inr (fun hz => h (mono_of_mono _ z))
  rcases common rfl f hf with h|h
  · erw [expand_degenerate k x _ h q, zero_mul, smul_zero]
  · erw [expand_degenerate k y _ h s, mul_zero, smul_zero]

theorem restore_mix (m n : ℕ) (x y : Grid (L k)) :
    expand k (shrink k (mix k m n (expand k x) (expand k y))) =
      mix k m n (expand k x) (expand k y) := by
  simp only [mix, map_sum, restore_pair]

end
end GLCTorusAW
