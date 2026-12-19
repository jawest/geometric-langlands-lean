import GLCWideMapping
import GLCSpaceBridgeLoop
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

open SimplicialModule Moore MonoidalCategory
open SpaceBridge (Based)
open FieldStages.Weights.Telescope.Compact (push)
variable {M : SimplicialObject (ModuleCat.{u} k)}

/-- A Moore relation can be witnessed by a single actual square,
with both vertical sides fixed to the zero edge. -/
theorem square {x y : basedEdges M} : Based x y ↔ edgeClass M x = edgeClass M y := by
  refine ⟨SpaceBridge.square_invariant,fun e => ?_⟩
  obtain ⟨b,r,m,z⟩ := (edgeClass_eq_iff_triangle M y x).mp e.symm
  let a := (M.σ (1 : Fin 2)).hom x.val
  have d : (M.δ (0 : Fin 3)).hom a = 0 := by
    change (M.σ 1 ≫ M.δ (0 : Fin 3)).hom x.val = _
    rw [show M.σ 1 ≫ M.δ (0 : Fin 3) = M.δ 0 ≫ M.σ 0 from
      M.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)]
    change (M.σ 0).hom ((M.δ 0).hom x.val) = _
    rw [show (M.δ 0).hom x.val = 0 from x.property.1,map_zero]
  have c : (underlying M).δ 1 a = (underlying M).δ 1 b :=
    (congrArg (fun f => ModuleCat.Hom.hom f x.val)
      (M.δ_comp_σ_self (i := (1 : Fin 2)))).trans m.symm
  have l : (M.δ (2 : Fin 3)).hom a = x.val :=
    congrArg (fun f => ModuleCat.Hom.hom f x.val) (M.δ_comp_σ_succ (i := (1 : Fin 2)))
  let H : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ underlying M := {
    app _ w := KanSquare.run (S := underlying M) a b w.1.down w.2.down
    naturality _ _ θ := funext fun w => KanSquare.run_naturality (S := underlying M) a b c w.1.down w.2.down θ.unop }
  refine ⟨H,(KanSquare.run_start_left (S := underlying M) a b).trans l,?_,
    (KanSquare.run_start_right (S := underlying M) a b c).trans z,?_⟩
  · refine (KanSquare.run_one_right (S := underlying M) a b c (𝟙 ⦋1⦌)).trans ?_
    rw [op_id,FunctorToTypes.map_id_apply]
    exact r
  refine (KanSquare.run_one_left (S := underlying M) a b (𝟙 ⦋1⦌)).trans ?_
  rw [op_id,FunctorToTypes.map_id_apply]
  exact d

abbrev loops (A X : Ch k) := basedEdges ((maps A).obj X)
abbrev send (A : Ch k) (f : X ⟶ Y) := mapBasedEdge ((maps A).obj X) ((maps A).map f)

theorem leg_in_spaces (x : ConeData g 0) (A : Ch k) (j : J) :
    (Spaces.applyCone (Spaces.toSpaces A) x).cells.app _ (vertex j) =
      edge (Spaces.post A (inc x j)) :=
  (congrArg ((Spaces.toSpaces A).app _) (leg_exists x (vertex j)).choose_spec).trans
    (Spaces.edge_post A _)

theorem transition_in_spaces (g : shape J ⟶ ambient k) (A : Ch k) (f : i ⟶ j) :
    (g ≫ Spaces.toSpaces A).app _ (interval f) = edge (Spaces.post A (along g f)) :=
  (congrArg ((Spaces.toSpaces A).app _) (arrow_exists g f).choose_spec).trans
    (Spaces.edge_post A _)

theorem send_value (A : Ch k) (f : X ⟶ Y) (x : loops A X) :
    (send A f x).val = (Spaces.post A f).app (op ⦋1⦌) x.val := rfl

theorem action (f : X ⟶ Y) (x : loops A X) :
    edgeClass _ (send A f x) = (push 1 A f).hom (edgeClass _ x) :=
  (edgeClass_naturality _ ((maps A).map f) x).symm

variable [IsFiltered J] {w : ConeData g 0} (hw : IsColimitVertex g w)
    (good : PerfectNerve.Good A)
include hw good

theorem lift_loop (x : loops A (tip w)) :
    ∃ i, ∃ y : loops A (stage g i), Based (send A (inc w i) y) x := by
  obtain ⟨i,c,h⟩ := mapping_lift hw 1 good (edgeClass _ x)
  obtain ⟨y,e⟩ := edgeClass_surjective ((maps A).obj (stage g i)) c
  refine ⟨i,y,square.mpr ?_⟩
  rw [action]
  erw [e]
  exact h

theorem meet_loop (x : loops A (stage g i)) (y : loops A (stage g j)) :
    Based (send A (inc w i) x) (send A (inc w j) y) ↔
    ∃ l, ∃ (f : i ⟶ l) (p : j ⟶ l), Based (send A (along g f) x) (send A (along g p) y) := by
  simp only [square,action]
  constructor
  · exact mapping_meet hw 1 good _ _
  rintro ⟨l,f,p,e⟩
  have r := congrArg (fun m => (push 1 A (inc w l)).hom m) e
  change (push 1 A (along g f) ≫ push 1 A (inc w l)).hom _ =
    (push 1 A (along g p) ≫ push 1 A (inc w l)).hom _ at r
  erw [(cone w 1 A).w f,(cone w 1 A).w p] at r
  exact r

end GLCFoundations.FilteredField.Wide
