import GLCHigherMoore

/-! Two adjacent nonzero faces give the same normalized class at every
position. Move an isolated face to zero by subtracting degeneracies. -/
open CategoryTheory Simplicial
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u v
namespace GLCFoundations.HigherMoore
variable {n : ℕ}

theorem off {C : Type u} [Category.{v} C] (D : SimplicialObject C)
    (i : Fin (n+2)) (j : Fin (n+3)) (a : j ≠ i.castSucc) (b : j ≠ i.succ) :
    ∃ (s : Fin (n+2)) (r : Fin (n+1)), D.σ i ≫ D.δ j = D.δ s ≫ D.σ r := by
  have h : j.val ≠ i.val := fun e => a (Fin.ext e)
  have g : j.val ≠ i.val + 1 := fun e => b (Fin.ext e)
  by_cases t : j.val < i.val
  · let s : Fin (n+2) := ⟨j.val,by omega⟩
    let r : Fin (n+1) := ⟨i.val-1,by omega⟩
    refine ⟨s,r,?_⟩
    rw [show i = r.succ from Fin.ext (by simp [r]; omega),
      show j = s.castSucc from rfl]
    exact D.δ_comp_σ_of_le (by simp [Fin.le_def,s,r]; omega)
  let s : Fin (n+2) := ⟨j.val-1,by omega⟩
  let r : Fin (n+1) := ⟨i.val,by omega⟩
  refine ⟨s,r,?_⟩
  rw [show i = r.castSucc from rfl,show j = s.succ from Fin.ext (by simp [s]; omega)]
  exact D.δ_comp_σ_of_gt (by simp [Fin.lt_def,s,r]; omega)

variable {k : Type u} [Field k] (X : SimplicialObject (ModuleCat.{u} k))

theorem dup (x : closed X n) (i : Fin (n+2)) (j : Fin (n+3)) :
    (X.δ j).hom ((X.σ i).hom x.val) =
      if j = i.castSucc ∨ j = i.succ then x.val else 0 := by
  change (X.σ i ≫ X.δ j).hom x.val = _
  split
  · next h =>
      rcases h with rfl|rfl
      · rw [X.δ_comp_σ_self]; rfl
      · rw [X.δ_comp_σ_succ]; rfl
  · next h =>
      obtain ⟨s,r,e⟩ := off X i j (not_or.mp h).1 (not_or.mp h).2
      rw [e]
      change (X.σ r).hom ((X.δ s).hom x.val) = 0
      rw [x.property s,map_zero]

theorem isolated (j : Fin (n+3)) (x : closed X n) (t : X _⦋n+2⦌)
    (h : ∀ r : Fin (n+3), (X.δ r).hom t = if r = j then x.val else 0) :
    cls X n x = 0 := by
  induction j using Fin.induction generalizing t with
  | zero =>
    rw [← map_zero (cls X n),eq_iff]
    refine ⟨t, fun i => ?_,?_⟩
    · rw [h,if_neg (Fin.succ_ne_zero _)]
    · rw [h,if_pos rfl,show (0 : closed X n).val = 0 from rfl,sub_zero]
  | succ i ih =>
    apply ih ((X.σ i).hom x.val - t)
    intro r
    rw [map_sub,dup,h]
    by_cases e : r = i.succ
    · subst r
      simp [show i.succ ≠ i.castSucc from fun a => by
        have := congrArg Fin.val a; simp at this]
    simp [e]

theorem adjacent (x y : closed X n) (i : Fin (n+2)) (t : X _⦋n+2⦌)
    (a : (X.δ i.castSucc).hom t = x.val) (b : (X.δ i.succ).hom t = y.val)
    (c : ∀ j, j ≠ i.castSucc → j ≠ i.succ → (X.δ j).hom t = 0) :
    cls X n x = cls X n y := by
  rw [← sub_eq_zero,← map_sub]
  apply isolated X i.castSucc _ (t - (X.σ i).hom y.val)
  intro j
  rw [map_sub,dup]
  by_cases e : j = i.castSucc
  · subst j
    rw [a,if_pos (Or.inl rfl),if_pos rfl]; rfl
  by_cases g : j = i.succ
  · subst j
    rw [b,if_pos (Or.inr rfl),if_neg e,sub_self]
  simp [e,g,c j e g]

theorem realize (x y : closed X n) (h : cls X n x = cls X n y) :
    ∃ t : X _⦋n+2⦌, (X.δ 0).hom t = x.val ∧ (X.δ 1).hom t = y.val ∧
      ∀ j, j ≠ 0 → j ≠ 1 → (X.δ j).hom t = 0 := by
  obtain ⟨t,ht,e⟩ := (eq_iff X x y).mp h
  refine ⟨t + (X.σ 0).hom y.val,?_,?_,?_⟩
  · rw [map_add,dup,e,Fin.castSucc_zero,if_pos (Or.inl rfl),sub_add_cancel]
  · rw [map_add,dup,show (1 : Fin (n+3)) = (0 : Fin (n+2)).succ from rfl,
      ht,if_pos (Or.inr rfl),zero_add]
  intro j a b
  rw [map_add,dup,Fin.castSucc_zero,show (0 : Fin (n+2)).succ = 1 from rfl,if_neg (not_or.mpr ⟨a,b⟩),add_zero]
  cases j using Fin.cases with
  | zero => contradiction
  | succ r => exact ht r

end GLCFoundations.HigherMoore
