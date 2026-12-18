import GLCWindowTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.SpaceBridge
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

variable {C B : Type (u+1)} [Category.{u} C] [Category.{u} B]
def send (a : Patch C n) (F : C ⥤ B) : Patch B n where
  base := a.base ⋙ F
  tip := F.obj a.tip
  toTip i := F.map (a.toTip i)
  law i j g := (F.map_comp _ _).symm.trans (congrArg F.map (a.law i j g))

theorem sent_node (a : Patch C n) (F : C ⥤ B) (i : Idx (n+1)) :
    F.obj (a.node i) = (send a F).node i := by
  by_cases h : i.val < n+1
  · rw [a.old h,(send a F).old h];rfl
  rw [a.last h,(send a F).last h];rfl

theorem sent_word (a : Patch C n) (F : C ⥤ B) :
    a.word ⋙ F = (send a F).word := by
  refine CategoryTheory.Functor.ext (sent_node a F) ?_
  intro i j f
  change F.map (a.extend f) = eqToHom _ ≫ (send a F).extend f ≫ eqToHom _
  by_cases b : j.val < n+1
  · simp only [Patch.extend,dif_pos b,Functor.map_comp,eqToHom_map,assoc,
      eqToHom_trans_assoc,eqToHom_trans]
    rfl
  by_cases h : i.val < n+1
  · simp only [Patch.extend,dif_neg b,dif_pos h,Functor.map_comp,eqToHom_map,assoc,
      eqToHom_trans_assoc,eqToHom_trans]
    rfl
  simp only [Patch.extend,dif_neg b,dif_neg h,Functor.map_comp,eqToHom_map,assoc,
    eqToHom_trans_assoc,eqToHom_trans]

end GLCFoundations.FilteredField.SpaceBridge
