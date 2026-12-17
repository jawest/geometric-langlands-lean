import GLCTransferJoin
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

variable {d : shape.{u} ⟶ S} (z : ConeData d 0)

theorem reach_start : (under d).δ 1 (reach z) = baseCone d := by
  apply ConeData.ext
  · change S.map (SimplexCategory.δ (1 : Fin 2)).op (z.cells.app _ star) = _
    rw [show SimplexCategory.δ (1 : Fin 2) = front 0 0 from by ext i : 3; fin_cases i; rfl]
    exact congrFun (NatTrans.congr_app z.base _) star
  apply NatTrans.ext
  funext t a
  change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ (1 : Fin 2))).op
    (S.map (pair _).op (z.cells.app _ (extra (n := t.unop.len) a))) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_start,op_comp,FunctorToTypes.map_comp_apply]
  exact congrArg (S.map (single t.unop.len).op)
    (congrFun (NatTrans.congr_app z.base _) (extra (n := t.unop.len) a))

theorem reach_end : (under d).δ 0 (reach z) = z := by
  apply ConeData.ext
  · change S.map (SimplexCategory.δ (0 : Fin 2)).op (z.cells.app _ star) = _
    rw [show SimplexCategory.δ (0 : Fin 2) = Cocones.back 0 0 from by ext i : 3; fin_cases i; rfl]
    exact congrFun (NatTrans.congr_app z.tail _) star
  apply NatTrans.ext
  funext t a
  change S.map (both (𝟙 ⦋t.unop.len⦌) (SimplexCategory.δ (0 : Fin 2))).op
    (S.map (pair _).op (z.cells.app _ (extra (n := t.unop.len) a))) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,pair_end]
  exact (FunctorToTypes.naturality _ _ z.cells (Right.initial t.unop.len).op
    (extra (n := t.unop.len) a)).symm.trans
    (congrArg (z.cells.app _) (extra_head (n := t.unop.len) a))

theorem base_value (d : shape.{u} ⟶ S) :
    (baseCone d).cells.app _ star = d.app _ (extra star) := by
  change S.map (single 0).op _ = _
  rw [show single 0 = 𝟙 ⦋1⦌ from by ext i : 3; fin_cases i <;> rfl,
    op_id,FunctorToTypes.map_id_apply]
  rfl

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
