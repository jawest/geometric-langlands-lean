import GLCBridgeBit
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}

theorem ins_start (b : (link i).obj t) : ins b (clock t 0) = start b := by
  apply flags_ext
  intro l
  ext v
  change (_ ∨ (_ ∧ (0 : Fin 2) = 1)) ↔ _
  simp

theorem ins_finish (b : (link i).obj t) : ins b (clock t 1) = finish b := by
  apply ins_ext
  · intro l
    rw [ins_mid]
    exact iff_of_true rfl (Or.inl ((stem _ _).obj l).right)
  intro l x
  rw [ins_bump]
  change _ ↔ _ ∈ ((stem n t).obj l).I ∨ _ ∈ ((upPath b).obj l).I
  rw [high_mem]
  refine ⟨Or.inr,fun h => h.elim (fun e => ?_) id⟩
  exact (not_le_of_gt (show mid n < bump (bump x) from Fin.succ_lt_succ_iff.mpr (Fin.succ_pos x.down))
    (((stem n t).obj l).le_right _ e)).elim

theorem ins_join (b : (link i).obj t) (r : I.obj t) (c : (paths (bump i) (bump j)).obj t) :
    ins (Right.join b c) r = Right.join (ins b r) (upPath c) := by
  apply ins_ext
  · intro l
    change _ ↔ mid n ∈ ((ins b r).obj l).I ∨ mid n ∈ ((upPath c).obj l).I
    rw [ins_mid,ins_mid,show mid n = bump (first (n+1)) from rfl,high_mem]
    exact ⟨Or.inl,fun h => h.elim id fun e =>
      (not_le_of_gt (show first _ < bump i from Fin.succ_pos _) ((c.obj l).left_le _ e)).elim⟩
  intro l x
  change _ ↔ bump (bump x) ∈ ((ins b r).obj l).I ∨ bump (bump x) ∈ ((upPath c).obj l).I
  rw [ins_bump,ins_bump,high_mem]
  rfl

theorem ins_push (θ : ⦋m⦌ ⟶ ⦋n⦌) {v : V.{u} m} (b : (link v).obj t) (r : I.obj t) :
    Cell.pushed (Span.shift θ) (ins b r) = ins (Cell.pushed θ b) r := by
  apply ins_ext
  · intro l
    rw [ins_mid,← ins_mid b r,show mid n = bump (first (n+1)) from rfl,push_mem]
    constructor
    · rintro ⟨y,h,e⟩
      obtain rfl|⟨y,rfl⟩ := Span.split y
      · exact h
      exact (first_ne (act θ y) e.symm).elim
    exact fun h => ⟨_,h,rfl⟩
  intro l x
  rw [ins_bump,push_mem,push_mem]
  constructor
  · rintro ⟨y,h,e⟩
    obtain rfl|⟨y,rfl⟩ := Span.split y
    · exact (first_ne x e).elim
    exact ⟨y,(ins_bump _ _ _ _).mp h,bump_inj e⟩
  rintro ⟨y,h,rfl⟩
  exact ⟨bump y,(ins_bump _ _ _ _).mpr h,rfl⟩

def separate (i : V.{u} n) : link (bump i) ⟶ link i ⊗ I where
  app t b := ((erase i).app t b,bit b)
  naturality _ _ φ := funext fun b => Prod.ext (congrFun ((erase i).naturality φ) b) rfl

end GLCFoundations.Spaces.Bridge
