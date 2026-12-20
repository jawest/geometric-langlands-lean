import GLCWindowGlueRelative
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.WindowGlue
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Neighborhood (Window coneCondition)
open Overlap (view seen cut)
open SpaceBridge (Out)
variable {K S X P Y : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

namespace Example
open ChartColimit (Normal fold fold_front fold_tip)
open Rungs.Example (marks markMore old new)
open RayCone.Example (square sheet cap)
open Neighborhood.Example (wide cone)

theorem normal_labels : Normal (Rungs.Example.cone (𝟙 marks)) := by
  constructor
  · apply ULift.ext
    funext f
    change (markMore (n:=0) (ULift.up (fun _ => 0))).down f = 0
    unfold markMore
    dsimp only
    split <;> rfl
  intro n a
  apply ULift.ext
  funext f
  change (markMore (markMore a)).down f = (markMore a).down (f ≫ fold n)
  by_cases h : f.toOrderHom (Fin.last _) = Fin.last _
  · rw [new _ f h]
    symm
    apply new
    change (fold n).toOrderHom (f.toOrderHom (Fin.last _)) = Fin.last _
    rw [h]
    exact congrArg (fun p => p.toOrderHom 0) (fold_tip n)
  obtain ⟨g,rfl⟩ := Rungs.only_old f h
  rw [old,assoc,fold_front,comp_id]

theorem square_ext (x y : square _⦋n+1⦌)
    (e : square.map (Right.initial n).op x = square.map (Right.initial n).op y)
    (w : square.map (Right.tip n).op x = square.map (Right.tip n).op y) : x = y := by
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ => Subsingleton.elim _ _)
  intro i
  induction i using Fin.lastCases with
  | last => exact congrArg (fun z => z.obj 0) w
  | cast i => exact congrArg (fun z => z.obj i) e

theorem normal_square : Normal cap := by
  constructor
  · apply square_ext
    · rw [cap.head,show Right.initial 0 = SimplexCategory.δ (1 : Fin 2) from by
        ext i : 3;fin_cases i;rfl]
      exact (Fixed.reflexive square _ 1).symm
    rw [cap.tail,show Right.tip 0 = SimplexCategory.δ (0 : Fin 2) from by
      ext i : 3;fin_cases i;rfl]
    exact (Fixed.reflexive square _ 0).symm
  intro n x
  apply square_ext
  · rw [cap.head,← FunctorToTypes.map_comp_apply,← op_comp,fold_front,op_id,
      FunctorToTypes.map_id_apply]
    rfl
  rw [cap.tail,← FunctorToTypes.map_comp_apply,← op_comp,fold_tip,cap.tail]

abbrev summit := cone (𝟙 wide)

theorem normal : Normal summit where
  unit := funext fun _ => Prod.ext normal_labels.unit normal_square.unit
  twice x := funext fun i =>
    Prod.ext (normal_labels.twice (x i).1) (normal_square.twice (x i).2)

/-- This specific uncountable example admits a normalized global cap.
Its universal vertex is constructed before any window is selected. -/
theorem universal {S : SSet.{1}} [SSet.Quasicategory S] (d : wide ⟶ S) :
    IsColimitVertex d (summit.baseCone d) := ChartColimit.terminal_colimit normal d

end Example

end GLCFoundations.WindowGlue
