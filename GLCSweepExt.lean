import GLCSweepBoundary

/-! # The mixed maps detect equality inside the genuine cocone fiber -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

theorem object_labels (x : V.{u} (n+p+1)) :
    (cell T X c d).obj (pt x) = label T X d n x := by
  obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split x
  · exact (src T X c d w).trans (labelL T X d w).symm
  exact (dst T X c d w).trans (labelR T X d w).symm

theorem ext (b : (fiber T X) _⦋n⦌)
    (h : ∀ {p : ℕ} (d : StringOf X p) {i : V.{u} p} {j : V.{u} n}
      {t : SimplexCategoryᵒᵖ} (a : (cross i j).obj t),
      read T X c d a = read T X b d a) : c = b := by
  apply Subtype.ext
  apply ConeData.ext
  · exact c.property.trans b.property.symm
  apply NatTrans.ext
  funext t w
  let d : StringOf X t.unop.len := w.down
  change cell T X c d = cell T X b d
  apply nerve_ext (fun x => (object_labels T X c d x).trans (object_labels T X b d x).symm)
  intro i j s a
  obtain ⟨i,rfl⟩|⟨i,rfl⟩ := split i <;> obtain ⟨j,rfl⟩|⟨j,rfl⟩ := split j
  · exact moved (src T X b d i) (src T X b d j)
      ((pure_left T X c d a).trans (pure_left T X b d a).symm)
  · exact moved (src T X b d i) (dst T X b d j) (show
      Right.move (src T X c d i) (dst T X c d j) _ =
        Right.move (src T X b d i) (dst T X b d j) _ from h d a)
  · exact (not_le_of_gt (sep j i) (SimplicialThickening.Path.le (a.obj 0))).elim
  exact moved (dst T X b d i) (dst T X b d j)
    ((pure_right T X c d a).trans (pure_right T X b d a).symm)

end GLCFoundations.FieldStages.Weights.Sweep
