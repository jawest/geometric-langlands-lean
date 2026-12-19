import GLCTailChartOffset
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost PathRect
local instance (F : Type) [Field F] : Preadditive (Obj F) := functorCategoryPreadditive
variable {F : Type} [Field F]
local notation "U" => LinearPost.nerve F

/-- Store the old track in the new target. Pull it back along
the source projection and add its based path difference. -/
abbrev transition (T : U _⦋2⦌) := (proj (long02 T) ≫ first T) + offset (long02 T) (short12 T)
abbrev square (T : U _⦋2⦌) := triangle (transition T) (start (short12 T))

theorem readback (T : U _⦋2⦌) :
    transition T ≫ proj (short12 T) = proj (long02 T) ≫ short01 T ∧
    PathRect.pre (PathRect.back (long02 T) ≫ transition T) (walk (short12 T)) =
      trianglePath T := by
  unfold transition
  rw [Preadditive.add_comp,offset_proj,add_zero,assoc,(edges T).1,Preadditive.comp_add,
    back_offset,add_zero,← assoc,back_proj,id_comp]
  exact ⟨rfl,(edges T).2.2⟩

theorem read_leg (x : U _⦋1⦌) :
    (U).δ 1 (PairRect.corner x) = edge (start (arrow x)) :=
  (withPath_faces _ _ _ (walk_end _) _ (walk_start _)).2.2

theorem meet (T : U _⦋2⦌) :
    (U).δ 1 (square T) = (U).δ 1 (PairRect.corner ((U).δ 1 T)) ∧
    (U).δ 0 (square T) = (U).δ 1 (PairRect.corner ((U).δ 0 T)) := by
  rw [read_leg,read_leg]
  refine ⟨(triangle_faces _ _).2.2.trans ?_,(triangle_faces _ _).2.1⟩
  unfold transition
  rw [Preadditive.add_comp,offset_start,assoc,(edges T).2.1,add_sub_cancel]

end GLCFoundations.TailChart
