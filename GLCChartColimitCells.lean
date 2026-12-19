import GLCChartColimitStrict
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost
variable {F : Type} [Field F] {J : Type}
local notation "N" => LinearPost.nerve F
variable {T : BranchRect.Input J (LinearPost.nerve F)} (p : BranchRect.Steps T)
open FieldStages.Weights.Telescope.Idem.Transfer (single pair)
open BranchRect (generator node)
open CategoryTheory.Limits (WalkingParallelFamily)
open SimplicialCategory

abbrev recovered := (chart J).reach (cone p)

theorem recover_tip : (recovered p).tip = edge p.h := leg p

set_option maxHeartbeats 600000
theorem recover_cell (i : J) :
    (recovered p).cells.app _ (generator i) = p.bottom i := by
  let w := (chart J).add (generator i)
  change (N).map (pair 1).op ((N).map (single 2).op (strict (tile p w.down).word)) = _
  rw [show pair 1 = 𝟙 ⦋3⦌ by rfl,show single 2 = 𝟙 ⦋3⦌ from by
    ext j : 3;fin_cases j <;> rfl,op_id,FunctorToTypes.map_id_apply,FunctorToTypes.map_id_apply]
  apply congrArg (@strict (Obj F) _ _ 3)
  refine ComposableArrows.ext₃ rfl rfl rfl rfl ?_ ?_ ?_
  all_goals simp only [eqToHom_refl,id_comp,comp_id]
  · change 𝟙 _ ≫ (model p).map ((𝟙 _ ≫ line i ≫ 𝟙 _)) ≫ 𝟙 _ = p.j i
    rw [id_comp,comp_id,id_comp,comp_id,on_line]
  · change 𝟙 _ ≫ (model p).map ((𝟙 _ ≫ WithTerminal.homFrom (WalkingParallelFamily.one : Family J)) ≫ 𝟙 _) ≫ 𝟙 _ = p.fork.π
    rw [id_comp,comp_id,id_comp,comp_id];rfl
  change (𝟙 _ ≫ (ordinary p).ι.app (top J)) ≫ 𝟙 _ = p.h
  rw [id_comp,comp_id,on_top]

theorem recover_node (a : Family J) :
    (recovered p).cells.app (op ⦋0⦌) (node a _) = CoherentNerve.triangle (p.fork.ι.app a) p.h := by
  let w := (chart J).add (n:=0) (node a _)
  change (N).map (pair 0).op ((N).map (single 1).op (strict (tile p w.down).word)) = _
  rw [show pair 0 = 𝟙 ⦋2⦌ by rfl,show single 1 = 𝟙 ⦋2⦌ from by
    ext j : 3;fin_cases j <;> rfl,op_id,FunctorToTypes.map_id_apply,FunctorToTypes.map_id_apply]
  apply congrArg (@strict (Obj F) _ _ 2)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  all_goals simp only [eqToHom_refl,id_comp,comp_id]
  · change 𝟙 _ ≫ (model p).map ((𝟙 _ ≫ WithTerminal.homFrom a) ≫ 𝟙 _) ≫ 𝟙 _ = p.fork.ι.app a
    rw [id_comp,comp_id,id_comp,comp_id];rfl
  change (𝟙 _ ≫ (ordinary p).ι.app (top J)) ≫ 𝟙 _ = p.h
  rw [id_comp,comp_id,on_top]

end GLCFoundations.ChartColimit
