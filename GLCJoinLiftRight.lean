import GLCJoinLiftRestriction

/-! # A non-final horn lifting property induces Kan fibrations on right maps -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Lifting
open Right (arr)
variable {p q r m n l : ℕ} {S K L : SSet.{u}}

open Right (extend space initial tip)
variable {i : Fin (n+2)} {x y : S _⦋0⦌}

theorem extend_face (j : Fin (n+2)) : extend (SimplexCategory.δ j) = SimplexCategory.δ j.castSucc := by
  ext a : 3
  induction a using Fin.lastCases with
  | last =>
    rw [Right.extend_tip]
    exact (Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))).symm
  | cast a =>
    rw [Right.extend_old]
    change (j.succAbove a).castSucc = j.castSucc.succAbove a.castSucc
    by_cases h : a.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.succAbove_castSucc_of_lt _ _ h]
    rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),Fin.succAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h))]
    rfl

theorem initial_face (n : ℕ) : initial n = SimplexCategory.δ (Fin.last (n+1)) := by
  ext a : 3
  exact (Fin.succAbove_last_apply a).symm

theorem right_face (z : (space x y) _⦋n+1⦌) (j : Fin (n+2)) :
    S.δ j.castSucc z.val = ((space x y).δ j z).val :=
  congrArg (fun f : ⦋n+1⦌ ⟶ ⦋n+2⦌ => S.map f.op z.val) (extend_face j).symm

theorem right_last (z : (space x y) _⦋n⦌) : S.δ (Fin.last (n+1)) z.val = S.map (down n).op x := by
  change S.map (SimplexCategory.δ _).op _ = _
  rw [← initial_face]
  exact z.property.1

variable (w : Horn (space x y) i)

def extra : ∀ j : Fin (n+3), j ≠ i.castSucc → S _⦋n+1⦌ :=
  Fin.lastCases (fun _ => S.map (down (n+1)).op x)
    (fun j h => (w.face ⟨j,fun e => h (congrArg Fin.castSucc e)⟩).val)

theorem extra_old (j : Fin (n+2)) (h) :
    extra w j.castSucc h = (w.face ⟨j,fun e => h (congrArg Fin.castSucc e)⟩).val := by
  simp [extra]

theorem extra_last (h) : extra w (Fin.last _) h = S.map (down (n+1)).op x := by
  simp [extra]

def append : Span.Under.Fan S i.castSucc where
  face := extra w
  overlap a b e ha hb := by
    induction b using Fin.lastCases with
    | last =>
      change S.δ a (extra w (Fin.last _) hb) = _
      rw [extra_last,extra_old,right_last]
      change S.map (SimplexCategory.δ a).op (S.map (down (n+1)).op x) = _
      rw [← FunctorToTypes.map_comp_apply,← op_comp]; rfl
    | cast b =>
      obtain ⟨a,rfl⟩ := Fin.eq_castSucc_of_ne_last (e.trans_lt (Fin.castSucc_lt_last b)).ne
      have l : a.castSucc ≠ i := fun h => ha (congrArg Fin.castSucc h)
      have r : b.succ ≠ i := fun h => hb (congrArg Fin.castSucc h)
      cases n with
      | zero => fin_cases a; fin_cases b; fin_cases i <;> contradiction
      | succ n =>
        have q := w.compat ⟨b.succ,r⟩ ⟨a.castSucc,l⟩ (SimplexCategory.δ a) (SimplexCategory.δ b)
          (SimplexCategory.δ_comp_δ (show a ≤ b from e))
        change S.δ a.castSucc (extra w b.succ.castSucc hb) = _
        rw [extra_old,extra_old,right_face,right_face]
        exact congrArg Subtype.val q

theorem append_match {T : SSet.{u}} (p : S ⟶ T)
    (z : (space (p.app _ x) (p.app _ y)) _⦋n+1⦌) (h : (w.map (Maps.act p x y)).Matches z) :
    ((append w).map p).Matches z.val := by
  intro j hj
  change T.δ j z.val = p.app _ (extra w j hj)
  induction j using Fin.lastCases with
  | last => rw [extra_last,right_last,FunctorToTypes.naturality]
  | cast j =>
    rw [extra_old,right_face]
    exact congrArg Subtype.val (h ⟨j,fun e => hj (congrArg Fin.castSucc e)⟩)

theorem append_recover {a : S _⦋n+2⦌} (h : (append w).Matches a) :
    ∃ z : (space x y) _⦋n+1⦌, z.val = a ∧ w.Matches z := by
  have old (j : Kept i) : S.δ j.val.castSucc a = (w.face j).val :=
    (h _ (fun e => j.property (Fin.castSucc_injective _ e))).trans (extra_old w _ _)
  have last := (h (Fin.last _) (Fin.castSucc_lt_last i).ne').trans (extra_last w _)
  refine ⟨⟨a,?_,?_⟩,rfl,?_⟩
  · rw [initial_face]; exact last
  · obtain ⟨j⟩ : Nonempty (Kept i) := by
      by_cases e : (0 : Fin (n+2)) = i
      · exact ⟨Fin.last (n+1),fun g => Fin.last_pos.ne (e.trans g.symm)⟩
      exact ⟨0,e⟩
    have e : tip n ≫ SimplexCategory.δ j.val.castSucc = tip (n+1) := by
      rw [← extend_face]
      ext t : 3; exact Right.extend_tip _
    change S.map (tip (n+1)).op a = y
    rw [← e,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg (S.map (tip n).op) (old j)).trans (w.face j).property.2
  intro j
  apply Subtype.ext
  rw [← right_face]
  exact old j

theorem BeforeLast.right {p : S ⟶ K} (hp : BeforeLast p) (x y : S _⦋0⦌) (i : Fin (n+2)) :
    HasLiftingProperty (Λ[n+1,i]).ι (Maps.act p x y) := by
  apply lift_horn
  intro w z h
  let f := append w
  have e := append_match w p z h
  have q : ((Horn.ofMap f.glue).map p).Matches z.val := by
    intro j
    exact (e _ j.property).trans (congrArg (p.app _) (f.glue_face _ j.property).symm)
  obtain ⟨a,ha,v⟩ := hp (Fin.castSucc_lt_last i) _ _ q
  have u : f.Matches a := fun j hj => (ha ⟨j,hj⟩).trans (f.glue_face j hj)
  obtain ⟨t,rfl,ht⟩ := append_recover w u
  exact ⟨t,ht,Subtype.ext v⟩

open SSet.modelCategoryQuillen in
theorem BeforeLast.kan {p : S ⟶ K} (hp : BeforeLast p) (x y : S _⦋0⦌) :
    HomotopicalAlgebra.Fibration (Maps.act p x y) := by
  rw [fibration_iff]
  intro U V f hf
  simp only [J,MorphismProperty.iSup_iff] at hf
  obtain ⟨m,⟨j⟩⟩ := hf
  exact BeforeLast.right hp x y j

end GLCFoundations.CoherentNerve.Cocones.Lifting
