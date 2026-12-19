import GLCFixedRead
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Fixed
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem
open Spaces (Kan)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}
open SpaceBridge
open MonoidalCategory
open CoherentNerve.Span (reverse)
open Cylinder (point route route_start route_end route_id advance fiber inside revTime revMap)
local notation "𝕀" => EndpointPath.I
variable {K L S : SSet.{u+1}} {r : K ⟶ L} (c : EndCap r) {d : L ⟶ S}
variable {b y : ConeData d 0}
local notation "WW" => under (r ≫ d)
local notation "R" => Cocones.restrict (d := d) r rfl

def travel (b y : ConeData d 0) :
    reverse (Out b y) ⊗ 𝕀 ⟶ SliceAt (W := WW) ((R).app _ y) where
  app t x := pack (W := WW) (prism c (n := t.unop.len) (b := b) (y := y) x.1
    (revTime.{u+1,u+1} x.2).down) (prism_target c _ _)
  naturality := by
    intro t s φ
    funext x
    apply Subtype.ext
    change prism c (n := s.unop.len) ((Out b y).map (revMap φ) x.1) (revTime.{u+1,u+1} (EndpointPath.I.map φ x.2)).down =
      ConeData.pull (Span.turn (Span.shift (Right.arr φ.unop))) _
    rw [moveIndex,Cylinder.revTime_map]
    exact (prism_natural c (n := t.unop.len) (m := s.unop.len) (b := b) (y := y) x.1 _ _).symm

theorem travel_route (x : (Out b y).obj t) (i : EndpointPath.I.{u+1}.obj t) :
    (proj (W := WW) ((R).app _ y)).app t ((travel c b y).app t (x,i)) =
      route (X := reverse WW) (c.reach b) i := by
  refine (project (W := WW) _).trans ((prism_source c (n := t.unop.len) x _).trans ?_)
  rw [zero_prepend];rfl

def stop (y : ConeData d 0) : 𝟙_ SSet ⟶ SliceAt (W := WW) ((R).app _ y) where
  app t _ := pack (W := WW) ((prepend c y).pull (clock (instant t.unop.len 0))) (by
    change (WW).map _ ((WW).map (clock (instant t.unop.len 0)).op (prepend c y)) = _
    rw [← FunctorToTypes.map_comp_apply,← op_comp,clock_tip,zero_prepend]
    rw [show instant 0 1 = SimplexCategory.δ 0 from by ext i : 3;fin_cases i;rfl]
    exact c.reach_end y)
  naturality := by
    intro t s φ
    funext _
    apply Subtype.ext
    change (WW).map (clock (instant s.unop.len 0)).op (prepend c y) = (WW).map (Span.turn (Span.shift (Right.arr φ.unop))).op
      ((WW).map (clock (instant t.unop.len 0)).op (prepend c y))
    rw [moveIndex,← FunctorToTypes.map_comp_apply,← op_comp,clock_extend]
    rfl

theorem stop_route (y : ConeData d 0) (t) (x) :
    (proj (W := WW) ((R).app _ y)).app t ((stop c y).app t x) =
      Cylinder.point (X := reverse WW) (c.baseCone d) t := by
  refine (project (W := WW) _).trans ?_
  change (WW).map _ ((WW).map (clock (instant t.unop.len 0)).op (prepend c y)) = _
  rw [← FunctorToTypes.map_comp_apply,← op_comp,clock_initial,zero_prepend]
  refine (route_start.{u+1,u+1} (X := WW) (t := t) (c.reach_start y)).trans ?_
  change _ = (WW).map (Span.turn (SimplexCategory.const ⦋t.unop.len⦌ ⦋0⦌ 0)).op _
  rw [show Span.turn (SimplexCategory.const ⦋t.unop.len⦌ ⦋0⦌ 0) = SimplexCategory.const _ _ 0
    from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _]
  rfl

end GLCFoundations.FilteredField.Fixed
