import GLCTransferBlock
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}

variable (d : shape.{u} ⟶ S)

/-- The extra last arrow makes a cocone in the full join model. -/
def baseCone : ConeData d 0 where
  tip := d.app _ star
  cells := {
    app t a := S.map (single t.unop.len).op (d.app _ (extra (n := t.unop.len) a))
    naturality := by
      intro t r φ
      funext a
      let f := Right.arr φ.unop
      change S.map (single _).op (d.app _ (extra (shape.map f.op a))) =
        S.map (both f (𝟙 _)).op (S.map (single _).op (d.app _ (extra (n := t.unop.len) a)))
      rw [extra_pull,FunctorToTypes.naturality,← FunctorToTypes.map_comp_apply,
        ← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,single_pull] }
  base := by
    apply NatTrans.ext
    funext t a
    change S.map (front _ _).op (S.map (single _).op (d.app _ (extra (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,single_front,← FunctorToTypes.naturality,extra_head]; rfl
  tail := by
    apply NatTrans.ext
    funext t a
    change S.map (Cocones.back _ _).op (S.map (single _).op (d.app _ (extra (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,single_back,← FunctorToTypes.naturality,extra_tip]
    rfl

variable {d} (z : ConeData d 0)

/-- Evaluate the mixed simplex of z on the extra last arrow.
Reassociating the join gives an edge with the original leg as tip. -/
def reach : ConeData d 1 where
  tip := z.cells.app _ star
  cells := {
    app t a := S.map (pair t.unop.len).op (z.cells.app _ (extra (n := t.unop.len) a))
    naturality := by
      intro t r φ
      funext a
      let f := Right.arr φ.unop
      change S.map (pair _).op (z.cells.app _ (extra (shape.map f.op a))) =
        S.map (both f (𝟙 _)).op (S.map (pair _).op (z.cells.app _ (extra (n := t.unop.len) a)))
      rw [extra_pull,FunctorToTypes.naturality]
      change S.map (pair _).op (S.map (both _ _).op _) = _
      rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,pair_pull]; rfl }
  base := by
    apply NatTrans.ext
    funext t a
    change S.map (front _ _).op (S.map (pair _).op (z.cells.app _ (extra (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_front,op_comp,FunctorToTypes.map_comp_apply]
    have h : S.map (front _ _).op (z.cells.app _ (extra (n := t.unop.len) a)) = d.app _ (extra (n := t.unop.len) a) :=
      congrFun (NatTrans.congr_app z.base _) (extra (n := t.unop.len) a)
    erw [h,← FunctorToTypes.naturality,extra_head]; rfl
  tail := by
    apply NatTrans.ext
    funext t a
    change S.map (Cocones.back _ _).op (S.map (pair _).op (z.cells.app _ (extra (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_back]
    exact (FunctorToTypes.naturality _ _ z.cells (Right.tip t.unop.len).op (extra (n := t.unop.len) a)).symm.trans
      (congrArg (z.cells.app _) (extra_tip (n := t.unop.len) a))

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
