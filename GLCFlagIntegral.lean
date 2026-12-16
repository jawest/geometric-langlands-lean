import GLCFlagCone

/-!
# Signed integration of compatible path-cube data

Cone the already integrated boundary, using the last face of the cone
as the distinguished face. The other faces cancel in pairs.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v w
namespace GLCFoundations.CoherentNerve.Right.Integration
open Corner

variable {M : Type v} [AddCommGroup M] {n : ℕ}

/-- Integrate a function on top-dimensional flags. The leading sign
compensates for deleting the last (appended) path. -/
def integral : (n : ℕ) → Test.{u} n n M → M
  | 0, f => f (first 0) (stairs 0)
  | n+1, f => (-1 : ℤ)^(n+1) • ∑ i : Fin (n+2), (-1 : ℤ)^i.val •
      integral n (along (SimplexCategory.δ i) (cone f))

theorem integral_map {N : Type w} [AddCommGroup N] (h : M →+ N) (f : Test.{u} n n M) :
    h (integral n f) = integral n (fun i a => h (f i a)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [integral, integral, map_zsmul, map_sum]
    simp only [map_zsmul, ih]
    rfl

theorem integral_zero : integral.{u} n (fun _ _ => (0 : M)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [integral]
    have h (i : Fin (n+2)) : integral n (along (SimplexCategory.δ i)
        (cone (fun (_ : V.{u} (n+1)) _ => (0 : M)))) = 0 := ih
    simp only [h, smul_zero, Finset.sum_const_zero]

-- The cancellation bijection of Mathlib's AlternatingFaceMapComplex.d_squared,
-- applied to weights depending on the composite ordinal map.
private theorem double_zero (w : (⦋n⦌ ⟶ ⦋n+2⦌) → M) :
    ∑ i : Fin (n+3), (-1 : ℤ)^i.val • ∑ j : Fin (n+2), (-1 : ℤ)^j.val •
      w (SimplexCategory.δ j ≫ SimplexCategory.δ i) = 0 := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, ← Finset.sum_product', Finset.univ_product_univ]
  let P := Fin (n + 2) × Fin (n + 3)
  let S : Finset P := {ij : P | ij.2.val ≤ ij.1.val}
  rw [← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero, ← Finset.sum_neg_distrib]
  let φ : ∀ ij : P, ij ∈ S → P := fun ij hij =>
    (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp hij).right ij.1.isLt), ij.1.succ)
  apply Finset.sum_bij φ
  · intro ij hij
    simp only [S, φ, Finset.mem_univ, Finset.compl_filter, Finset.mem_filter, true_and,
      Fin.val_succ, Fin.coe_castLT] at hij ⊢
    omega
  · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
    rw [Prod.mk_inj]
    exact ⟨by simpa [φ] using congrArg Prod.snd e,
      by simpa [φ] using congrArg Fin.castSucc (congrArg Prod.fst e)⟩
  · rintro ⟨i,j⟩ h
    simp only [S, Finset.mem_univ, forall_true_left, Prod.forall, Finset.compl_filter,
      not_le, Finset.mem_filter, true_and] at h
    refine ⟨(j.pred (by intro e; subst j; simp at h), i.castSucc), ?_, ?_⟩
    · simpa only [S, Finset.mem_univ, forall_true_left, Prod.forall, Finset.mem_filter,
        Fin.coe_castSucc, Fin.coe_pred, true_and] using Nat.le_sub_one_of_lt h
    · simp only [φ, Fin.castLT_castSucc, Fin.succ_pred]
  · rintro ⟨j,i⟩ h
    have he : i ≤ j.castSucc := (Finset.mem_filter.mp h).2
    dsimp only [φ, Fin.val_succ, Fin.coe_castLT]
    rw [SimplexCategory.δ_comp_δ'' he, pow_succ, mul_neg_one, neg_mul, neg_smul,
      neg_neg, mul_comm]

private def finalPath (i : V.{u} 1) : (leg i) _⦋0⦌ :=
  (CategoryTheory.Functor.const _).obj (full (le_end (old i)))

omit [AddCommGroup M] in
private theorem final_eq {f : Test.{u} 1 0 M} (hf : Good f) (i : V.{u} 1) :
    f i (finalPath i) = f (last 1) (finalPath (last 1)) := by
  have h : old i ≤ old (last 1) := Fin.le_last i.down
  let a : (paths (old i) (old (last 1))) _⦋0⦌ :=
    (CategoryTheory.Functor.const _).obj (full h)
  have e : finalPath i = join a (finalPath (last 1)) := by
    apply flags_ext
    intro r
    exact (Set.Icc_union_Icc_eq_Icc h (le_end _)).symm
  rw [e, hf]

private theorem initial_zero {f : Test.{u} 1 0 M} (hf : Good f) :
    ∑ i : Fin 2, (-1 : ℤ)^i.val • ∑ j : Fin 1, (-1 : ℤ)^j.val •
      integral 0 (along (SimplexCategory.δ i) (cone (face j.castSucc f))) = 0 := by
  have he (i : Fin 2) : integral 0 (along (SimplexCategory.δ i)
      (cone (face (Fin.castSucc (0 : Fin 1)) f))) = f (last 1) (finalPath (last 1)) := by
    rw [integral, along, cone, face, ← final_eq hf (act (SimplexCategory.δ i) (first 0))]
    apply congrArg (f _)
    apply flags_ext
    intro l
    fin_cases l
    exact cap_end _
  simp only [Fin.sum_univ_one, he]
  simp [Fin.sum_univ_two]

private theorem boundary_step (f : Test.{u} (n+1) n M)
    (h : ∑ i : Fin (n+2), (-1 : ℤ)^i.val • ∑ j : Fin (n+1), (-1 : ℤ)^j.val •
      integral n (along (SimplexCategory.δ i) (cone (face j.castSucc f))) = 0) :
    ∑ j : Fin (n+2), (-1 : ℤ)^j.val • integral (n+1) (face j f) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • integral n (along (SimplexCategory.δ i) f) := by
  rw [Fin.sum_univ_castSucc]
  simp only [integral, Fin.coe_castSucc, Fin.val_last, cone_last]
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rw [add_eq_right]
  rw [← smul_zero ((-1 : ℤ)^(n+1)), ← h]
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc, mul_comm _ ((-1 : ℤ)^(n+1)), mul_assoc, mul_comm ((-1 : ℤ)^j.val)]

theorem boundary {f : Test.{u} (n+1) n M} (hf : Good f) :
    ∑ j : Fin (n+2), (-1 : ℤ)^j.val • integral (n+1) (face j f) =
    ∑ i : Fin (n+2), (-1 : ℤ)^i.val • integral n (along (SimplexCategory.δ i) f) := by
  induction n with
  | zero => exact boundary_step f (initial_zero hf)
  | succ n ih =>
    apply boundary_step
    simp_rw [cone_face, face_along]
    have e (i : Fin (n+3)) := ih (hf.cone.along (SimplexCategory.δ i))
    simp_rw [e, along_along]
    exact double_zero (n := n) (fun θ => integral n (along θ (cone f)))

end GLCFoundations.CoherentNerve.Right.Integration
