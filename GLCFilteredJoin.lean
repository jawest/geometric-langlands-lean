import GLCFilteredReindex
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem.Transfer
variable {K L S : SSet.{u+1}} {r : K ⟶ L}

/-- A cone in the indexing simplicial set itself. The appended vertex is
constant and every reindexing acts on the preceding block. -/
structure EndCap (r : K ⟶ L) where
  top : L _⦋0⦌
  add : ∀ {n : ℕ}, K _⦋n⦌ → L _⦋n+1⦌
  head : ∀ {n : ℕ} (a : K _⦋n⦌), L.map (Right.initial n).op (add a) = r.app _ a
  tail : ∀ {n : ℕ} (a : K _⦋n⦌), L.map (Right.tip n).op (add a) = top
  pull : ∀ {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (a : K _⦋n⦌),
    add (K.map f.op a) = L.map (Right.extend f).op (add a)

namespace EndCap
variable (c : EndCap r)

def baseCone (d : L ⟶ S) : ConeData (r ≫ d) 0 where
  tip := d.app _ c.top
  cells := {
    app t a := S.map (single t.unop.len).op (d.app _ (c.add (n := t.unop.len) a))
    naturality := by
      intro t s φ
      funext a
      let f := Right.arr φ.unop
      change S.map (single _).op (d.app _ (c.add (K.map f.op a))) =
        S.map (both f (𝟙 _)).op (S.map (single _).op (d.app _ (c.add (n := t.unop.len) a)))
      rw [c.pull,FunctorToTypes.naturality,← FunctorToTypes.map_comp_apply,
        ← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,single_pull] }
  base := by
    apply NatTrans.ext
    funext t a
    change S.map (front _ _).op (S.map (single _).op (d.app _ (c.add (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,single_front,← FunctorToTypes.naturality,c.head];rfl
  tail := by
    apply NatTrans.ext
    funext t a
    change S.map (Cocones.back _ _).op (S.map (single _).op (d.app _ (c.add (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,single_back,← FunctorToTypes.naturality,c.tail]
    rfl
variable {d : L ⟶ S} (z : ConeData d 0)

/-- Evaluate the mixed simplex of z on the extra last arrow.
Reassociating the join gives an edge with the original leg as tip. -/
def reach : ConeData (r ≫ d) 1 where
  tip := z.cells.app _ c.top
  cells := {
    app t a := S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair t.unop.len).op (z.cells.app _ (c.add (n := t.unop.len) a))
    naturality := by
      intro t r φ
      funext a
      let f := Right.arr φ.unop
      change S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (z.cells.app _ (c.add (K.map f.op a))) =
        S.map (both f (𝟙 _)).op (S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (z.cells.app _ (c.add (n := t.unop.len) a)))
      rw [c.pull,FunctorToTypes.naturality]
      change S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (S.map (both _ _).op _) = _
      rw [← FunctorToTypes.map_comp_apply,← FunctorToTypes.map_comp_apply,← op_comp,← op_comp,pair_pull]; rfl }
  base := by
    apply NatTrans.ext
    funext t a
    change S.map (front _ _).op (S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_front,op_comp,FunctorToTypes.map_comp_apply]
    have h : S.map (front _ _).op (z.cells.app _ (c.add (n := t.unop.len) a)) = d.app _ (c.add (n := t.unop.len) a) :=
      congrFun (NatTrans.congr_app z.base _) (c.add (n := t.unop.len) a)
    erw [h,← FunctorToTypes.naturality,c.head]; rfl
  tail := by
    apply NatTrans.ext
    funext t a
    change S.map (Cocones.back _ _).op (S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_back]
    exact (FunctorToTypes.naturality _ _ z.cells (Right.tip t.unop.len).op (c.add (n := t.unop.len) a)).symm.trans
      (congrArg (z.cells.app _) (c.tail (n := t.unop.len) a))
theorem reach_start : (under (r ≫ d)).δ 1 (c.reach z) = c.baseCone d := by
  apply ConeData.ext
  · change S.map (SimplexCategory.δ (1 : Fin 2)).op (z.cells.app _ c.top) = _
    rw [show SimplexCategory.δ (1 : Fin 2) = front 0 0 from by ext i : 3; fin_cases i; rfl]
    exact congrFun (NatTrans.congr_app z.base _) c.top
  apply NatTrans.ext
  funext t a
  change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ (1 : Fin 2))).op
    (S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_start,op_comp,FunctorToTypes.map_comp_apply]
  exact congrArg (S.map (single t.unop.len).op)
    (congrFun (NatTrans.congr_app z.base _) (c.add (n := t.unop.len) a))

theorem reach_end : (under (r ≫ d)).δ 0 (c.reach z) = (Cocones.restrict r rfl).app _ z := by
  apply ConeData.ext
  · change S.map (SimplexCategory.δ (0 : Fin 2)).op (z.cells.app _ c.top) = _
    rw [show SimplexCategory.δ (0 : Fin 2) = Cocones.back 0 0 from by ext i : 3; fin_cases i; rfl]
    exact congrFun (NatTrans.congr_app z.tail _) c.top
  apply NatTrans.ext
  funext t a
  change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ (0 : Fin 2))).op
    (S.map (FieldStages.Weights.Telescope.Idem.Transfer.pair _).op (z.cells.app _ (c.add (n := t.unop.len) a))) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_end]
  exact (FunctorToTypes.naturality _ _ z.cells (Right.initial t.unop.len).op
    (c.add (n := t.unop.len) a)).symm.trans
    (congrArg (z.cells.app _) (c.head (n := t.unop.len) a))


end EndCap

end GLCFoundations.FilteredField
