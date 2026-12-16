import GLCFlagIntegral

/-! # Integration on simplices pulled back along the last-vertex map

Only the last facet survives a normalized test. On that facet coning
extends an identity cut to another identity cut.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right.Integration
open Corner
variable {n : ℕ} {i : V.{u} n}

private abbrev raised (j : Fin (n+2)) (a : (leg i) _⦋n⦌) :=
  cap ((push (act (extend (SimplexCategory.δ j))) (act_old _ i) (act_end _)).app (op ⦋n⦌) a)

private theorem cut_old (j : Fin (n+2)) (a : (leg i) _⦋n⦌) :
    initial n ≫ cut (raised j a) = cut a ≫ SimplexCategory.δ j := by
  rw [← cut_push]
  ext r : 3
  let b := (push (act (extend (SimplexCategory.δ j))) (act_old _ i) (act_end _)).app (op ⦋n⦌) a
  have he : (leg (act (SimplexCategory.δ j) i)).map (initial n).op (cap b) = b := by
    apply flags_ext
    intro l
    exact congrArg (fun p => p.I) (cap_old b l)
  exact congrArg (fun z => (cut z).toOrderHom r) he

private theorem cut_miss (j : Fin (n+1)) (a : (leg i) _⦋n⦌) :
    cut (raised j.castSucc a) ≠ 𝟙 _ := by
  intro h
  have e := cut_old j.castSucc a
  rw [h, Category.comp_id] at e
  exact Fin.succAbove_ne j.castSucc ((cut a).toOrderHom j)
    (congrArg (fun z => z.toOrderHom j) e.symm)

private theorem cut_keep (a : (leg i) _⦋n⦌) :
    cut (raised (Fin.last _) a) = 𝟙 _ ↔ cut a = 𝟙 _ := by
  let j := Fin.last (n+1)
  have e (r : Fin (n+1)) :
      (cut (raised j a)).toOrderHom r.castSucc = ((cut a).toOrderHom r).castSucc := by
    have h := congrArg (fun z => z.toOrderHom r) (cut_old j a)
    exact h.trans (congrFun Fin.succAbove_last _)
  constructor
  · intro h
    ext r : 3
    apply Fin.castSucc_injective _
    exact (e r).symm.trans (congrArg (fun z => z.toOrderHom r.castSucc) h)
  intro h
  ext r : 3
  induction r using Fin.lastCases with
  | cast r =>
    have hr := e r
    rw [h] at hr
    exact hr
  | last =>
    apply cut_last_of_mem
    erw [cap_end]
    exact ⟨Fin.le_last (act (SimplexCategory.δ (Fin.last (n+1))) i).down, le_end _⟩

variable {M : Type v} [AddCommGroup M]

theorem integral_cut (w : (⦋n⦌ ⟶ ⦋n⦌) → M) (hw : ∀ θ, θ ≠ 𝟙 _ → w θ = 0) :
    integral.{u} n (fun _ a => w (cut a)) = w (𝟙 _) := by
  classical
  induction n with
  | zero =>
    rw [integral, cut_stairs]
  | succ n ih =>
    let g : Test.{u} (n+1) (n+1) M := fun _ a => w (cut a)
    have early (j : Fin (n+1)) :
        along (SimplexCategory.δ j.castSucc) (cone g) = fun _ _ => 0 := by
      funext i a
      exact hw _ (cut_miss j a)
    let v : (⦋n⦌ ⟶ ⦋n⦌) → M := fun θ => if θ = 𝟙 _ then w (𝟙 _) else 0
    have keep : along (SimplexCategory.δ (Fin.last _)) (cone g) = fun _ a => v (cut a) := by
      funext i a
      change w (cut (raised (Fin.last _) a)) = _
      unfold v
      split
      · rw [(cut_keep a).mpr ‹_›]
      · exact hw _ (mt (cut_keep a).mp ‹_›)
    change integral (n+1) g = _
    erw [integral, Fin.sum_univ_castSucc, keep, ih v (by intro θ h; simp [v,h])]
    simp only [early, integral_zero, smul_zero, Finset.sum_const_zero, zero_add, Fin.val_last,
      smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    simp [v]

end GLCFoundations.CoherentNerve.Right.Integration
