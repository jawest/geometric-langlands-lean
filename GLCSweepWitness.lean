import GLCSweepPaint
/-! # Two nested paths with identical pairs of cuts but distinct colors -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
namespace Detector
variable {p q : ℕ} {i i' : V.{u} p} {j j' : V.{u} 2} {t s : SimplexCategoryᵒᵖ}

abbrev startPt := first.{u} 0
abbrev endTag : V.{u} 2 := ULift.up 2

def testPath (extra : Bool) : (cross startPt.{u} endTag) _⦋2⦌ where
  obj r := {
    I := {z | z = L 2 startPt ∨ z = v 0 2 ∨ (1 ≤ r ∧ z = v 0 0) ∨
      (extra = true ∧ 2 ≤ r ∧ z = v 0 1)}
    left := .inl rfl
    right := .inr (.inl rfl)
    left_le := fun z _ => show 0 ≤ (show V.{u} 3 from z).down from Fin.zero_le _
    le_right := fun z _ => show (show V.{u} 3 from z).down ≤ Fin.last 3 from Fin.le_last _ }
  map f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (h|h|⟨h,rfl⟩|⟨e,h,rfl⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨h.trans (leOfHom f),rfl⟩))
    exact .inr (.inr (.inr ⟨e,h.trans (leOfHom f),rfl⟩))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem same_cuts (r : Fin 3) :
    cuts ((testPath.{u} true).obj r) = cuts ((testPath false).obj r) := by
  apply Prod.ext
  · exact ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  have e (b : Bool) : (cuts ((testPath.{u} b).obj r)).2 =
      (if 1 ≤ r then ULift.up 0 else endTag) := by
    have h := cuts_spec ((testPath.{u} b).obj r)
    split
    · rename_i g
      exact le_antisymm (h.2.2.2 _ (.inr (.inr (.inl ⟨g,rfl⟩)))) (Fin.zero_le _)
    rename_i g
    rcases h.2.1 with q|q|q|q
    · exact (ne_of_lt (sep _ _) q.symm).elim
    · exact uniqueR q
    · exact (g q.1).elim
    exact (g (le_trans (show (1 : Fin 3) ≤ 2 by decide) q.2.1)).elim
  rw [e,e]

theorem paint_full : paint (testPath.{u} true) = 𝟙 _ := by
  ext r : 3
  fin_cases r <;> simp [paint,color,testPath,v,R,L,act,OrderHom.uliftMap,back,front,startPt,first] <;> try rfl
  rintro (h|h) <;> exfalso
  · exact (by decide : (1 : Fin 4) ≠ 0) (congrArg ULift.down h)
  exact (by decide : (1 : Fin 4) ≠ 3) (congrArg ULift.down h)

theorem paint_thin :
    paint (testPath.{u} false) = SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ 2 := by
  ext r : 3
  fin_cases r <;> simp [paint,color,testPath,v,R,L,act,OrderHom.uliftMap,back,front,startPt,first] <;> rfl

end Detector
end GLCFoundations.FieldStages.Weights.Sweep
