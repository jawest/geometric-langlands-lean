import GLCSumReindex
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)

/-- Constant simplicial set on the lifted set of labels. -/
abbrev discrete (J : Type u) := Cocones.const (ULift.{u+1} J)

def diagram : discrete J ⟶ ambient k where
  app t j := (ambient k).map (down t.unop.len).op (point (F j.down))
  naturality r t θ := by
    funext j
    change _ = (ambient k).map (arr θ.unop).op ((ambient k).map _ _)
    rw [← FunctorToTypes.map_comp_apply,← op_comp]
    rfl

abbrev full := under (diagram F)
abbrev targetMap := target (diagram F)

def piece (x : ConeData (diagram F) n) (j : J) : Cell x.tip (F j) where
  val := x.cells.app (op ⦋0⦌) (ULift.up j)
  base := by
    apply (source_of _).mp
    refine (congrFun (NatTrans.congr_app x.base (op ⦋0⦌)) (ULift.up j)).trans ?_
    change (ambient k).map (𝟙 ⦋0⦌).op (point (F j)) = _
    rw [op_id,FunctorToTypes.map_id_apply]
  tail := by
    change (ambient k).map (SimplexCategory.δ 0).op _ = _
    rw [← tail_index]
    exact congrFun (NatTrans.congr_app x.tail (op ⦋0⦌)) (ULift.up j)

theorem piece_pull (x : ConeData (diagram F) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (j : J) :
    piece F (x.pull θ) j = (piece F x j).pull θ := by
  apply Cell.ext
  change (ambient k).map (both (𝟙 ⦋0⦌) θ).op _ = _
  rw [both_zero]
  rfl

def spread (a : (ambient k) _⦋n⦌) (p : ∀ j, Cell a (F j)) : ConeData (diagram F) n where
  tip := a
  cells := {
    app t j := (mixed (ambient k) n).map (down t.unop.len).op (p j.down).val
    naturality r t θ := by
      funext j
      change _ = (mixed (ambient k) n).map θ ((mixed (ambient k) n).map _ _)
      rw [← FunctorToTypes.map_comp_apply]
      rfl }
  base := by
    apply NatTrans.ext
    funext t j
    refine (congrFun ((Cocones.diagram (ambient k) n).naturality (down t.unop.len).op)
      (p j.down).val).trans ?_
    exact congrArg ((ambient k).map _) ((source_of _).mpr (p j.down).base)
  tail := by
    apply NatTrans.ext
    funext t j
    refine (congrFun ((Cocones.apex (ambient k) n).naturality (down t.unop.len).op)
      (p j.down).val).trans ?_
    change (ambient k).map (back 0 n).op _ = a
    rw [tail_index]
    exact (p j.down).tail

theorem piece_spread (p : ∀ j, Cell a (F j)) (j : J) :
    piece F (spread F a p) j = p j := by
  apply Cell.ext
  change (mixed (ambient k) n).map (down 0).op (p j).val = _
  rw [show down 0 = 𝟙 ⦋0⦌ from by ext i : 3;exact Subsingleton.elim (α := Fin 1) _ _,op_id,FunctorToTypes.map_id_apply]

theorem spread_piece (x : ConeData (diagram F) n) : spread F x.tip (piece F x) = x := by
  apply ConeData.ext
  · rfl
  apply NatTrans.ext
  funext t j
  exact (congrFun (x.cells.naturality (down t.unop.len).op) j).symm

end GLCFoundations.FieldStages.Weights.Sums
