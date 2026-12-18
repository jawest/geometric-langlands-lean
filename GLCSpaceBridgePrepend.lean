import GLCSpaceBridgeBlock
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
variable {K L S : SSet.{u+1}} {r : K ⟶ L} (c : EndCap r) {d : L ⟶ S}
variable (z : ConeData d n)
def prepend : ConeData (r ≫ d) (n+1) where
  tip := z.cells.app _ c.top
  cells := {
    app t a := S.map (reassoc t.unop.len n).op (z.cells.app _ (c.add (n := t.unop.len) a))
    naturality := by
      intro t r φ
      funext a
      let f := Right.arr φ.unop
      change S.map (reassoc _ n).op (z.cells.app _ (c.add (K.map f.op a))) =
        S.map (both f (𝟙 _)).op (S.map (reassoc _ n).op (z.cells.app _ (c.add (n := t.unop.len) a)))
      rw [c.pull,FunctorToTypes.naturality]
      change S.map (reassoc _ n).op (S.map (both _ _).op _) = _
      rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,show both f (𝟙 ⦋n+1⦌) ≫ reassoc t.unop.len n = reassoc _ _ ≫ both (Right.extend f) (𝟙 ⦋n⦌) from by rw [← Span.shift_id n,reassoc_pull]]; rfl }
  base := by
    apply NatTrans.ext
    funext t a
    change S.map (front _ _).op (S.map (reassoc _ n).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,reassoc_left,op_comp,FunctorToTypes.map_comp_apply]
    have h : S.map (front _ _).op (z.cells.app _ (c.add (n := t.unop.len) a)) = d.app _ (c.add (n := t.unop.len) a) :=
      congrFun (NatTrans.congr_app z.base _) (c.add (n := t.unop.len) a)
    erw [h,← FunctorToTypes.naturality,c.head]; rfl
  tail := by
    apply NatTrans.ext
    funext t a
    change S.map (Cocones.back _ _).op (S.map (reassoc _ n).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,reassoc_right]
    exact (FunctorToTypes.naturality _ _ z.cells (Right.tip t.unop.len).op (c.add (n := t.unop.len) a)).symm.trans
      (congrArg (z.cells.app _) (c.tail (n := t.unop.len) a))

theorem lead : (prepend c z).pull (front 0 n) = c.baseCone d := by
  apply ConeData.ext
  · exact congrFun (NatTrans.congr_app z.base _) c.top
  apply NatTrans.ext
  funext t a
  change S.map (both (𝟙 ⦋t.unop.len⦌) (front 0 n)).op
    (S.map (reassoc _ n).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,reassoc_lead,op_comp,FunctorToTypes.map_comp_apply]
  exact congrArg (S.map (Transfer.single t.unop.len).op)
    (congrFun (NatTrans.congr_app z.base _) (c.add (n := t.unop.len) a))

theorem drop : (prepend c z).pull (back 0 n) = (Cocones.restrict r rfl).app _ z := by
  apply ConeData.ext
  · exact congrFun (NatTrans.congr_app z.tail _) c.top
  apply NatTrans.ext
  funext t a
  change S.map (both (𝟙 ⦋t.unop.len⦌) (back 0 n)).op
    (S.map (reassoc _ n).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,reassoc_drop]
  exact (FunctorToTypes.naturality _ _ z.cells (Right.initial t.unop.len).op
    (c.add (n := t.unop.len) a)).symm.trans
    (congrArg (z.cells.app _) (c.head (n := t.unop.len) a))

end GLCFoundations.FilteredField.SpaceBridge
