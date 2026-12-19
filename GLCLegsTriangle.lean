import GLCLegsCriterion
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

open SimplicialCategory
variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]

def Related {B D : C} (f g : B ⟶ D) : Prop :=
  ∃ w : (sHom B D) _⦋1⦌, (sHom B D).δ 1 w = homEquiv' _ _ f ∧
    (sHom B D).δ 0 w = homEquiv' _ _ g

theorem read_edge {B D : C} {a : (SimplicialNerve C) _⦋1⦌}
    {f : B ⟶ D} (h : a = edge f) : HEq (arrow a) f := by
  subst a
  rw [arrow_edge]

theorem move_relation {B D E B' D' E' : C} {f : B ⟶ D} {g : D ⟶ E} {h : B ⟶ E}
    {f' : B' ⟶ D'} {g' : D' ⟶ E'} {h' : B' ⟶ E'} (i : B = B') (j : D = D') (k : E = E')
    (a : HEq f f') (b : HEq g g') (c : HEq h h')
    (r : Related h (f ≫ g)) : Related h' (f' ≫ g') := by
  subst B' D' E'
  rwa [← eq_of_heq a,← eq_of_heq b,← eq_of_heq c]

theorem relation {B D E : C} (f : B ⟶ D) (g : D ⟶ E) (h : B ⟶ E)
    (z : (SimplicialNerve C) _⦋2⦌)
    (a : (SimplicialNerve C).δ 2 z = edge f)
    (b : (SimplicialNerve C).δ 0 z = edge g)
    (c : (SimplicialNerve C).δ 1 z = edge h) : Related h (f ≫ g) := by
  refine move_relation (f := short01 z) (g := short12 z) (h := long02 z)
    (congrArg (fun e => e.obj (edgePoint 0)) a)
    (congrArg (fun e => e.obj (edgePoint 1)) a)
    (congrArg (fun e => e.obj (edgePoint 1)) b)
    (read_edge a) (read_edge b) (read_edge c) ?_
  exact ⟨trianglePath z,trianglePath_src z,trianglePath_tgt z⟩

theorem image_vertex {D : Type (u+1)} [Category.{u} D] [SimplicialCategory D]
    (p : EnrichedFunctor SSet.{u} C D) (z : (SimplicialNerve C) _⦋1⦌) :
    homEquiv' _ _ (arrow ((Spaces.onNerve p).app (op ⦋1⦌) z)) =
      (p.map _ _).app (op ⦋0⦌) (homEquiv' _ _ (arrow z)) := by
  unfold homEquiv' arrow
  rw [Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {B : Ch k}

theorem action_vertex (f : B ⟶ B) :
    homEquiv' _ _ (Spaces.post B f) =
      (Spaces.action B B B).app (op ⦋0⦌) (homEquiv' _ _ f) := by
  rw [← Spaces.arrow_post]
  have t : homEquiv' _ _ (arrow (edge f)) = homEquiv' _ _ f := by rw [arrow_edge]; rfl
  exact (image_vertex (Spaces.fromSource B) (edge f)).trans
    (congrArg ((Spaces.action B B B).app (op ⦋0⦌)) t)

theorem detected (f g : B ⟶ B) (h : Related (Spaces.post B f) (Spaces.post B g)) :
    Nonempty (Homotopy f g) := by
  obtain ⟨w,i,j⟩ := h
  let a := Spaces.atId B B
  have d (l : Fin 2) (v : B ⟶ B)
      (e : (sHom _ _).δ l w = homEquiv' _ _ (Spaces.post B v)) :
      (sHom B B).δ l (a.app (op ⦋1⦌) w) = homEquiv' _ _ v := by
    refine (congrFun (a.naturality (SimplexCategory.δ l).op) w).symm.trans ?_
    refine (congrArg (a.app _) (e.trans (action_vertex v))).trans ?_
    exact congrFun (NatTrans.congr_app (Spaces.action_atId B B) (op ⦋0⦌)) (homEquiv' B B v)
  exact (homotopy_iff_mappingEdge k f g).mpr ⟨a.app _ w,d 1 f i,d 0 g j⟩

end GLCFoundations.FilteredField.Legs
