import GLCApexLiftTransfer

/-! # From left mapping contractions to actual right mapping spaces -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath

open Span.Under (RightInitial)
open Lifting (right_last right_face initial_face)
variable {E : SSet.{u}} {x : E _⦋0⦌}

theorem covers_out [SSet.Quasicategory E] (h : ∀ y, Cylinder.Shrinks (Cylinder.Mapped x y)) :
    Covers (Cylinder.out x) := by
  have g (y) : Extends (Cylinder.out x) y := extends_shrinks (Cylinder.out_left x) (h y)
  exact ⟨fun y => Extends.point (g y),fun w z e => boundary_at_last (out_before x) w z e (g _)⟩

theorem unit_contracts : Reflection.contracts (𝟙_ SSet.{u}) :=
  ⟨𝟙 _,hold _,rfl,rfl⟩

theorem right_out (hp : Covers (Cylinder.out x)) (y : E _⦋0⦌) :
    Covers (ChosenFiniteProducts.toUnit (Right.space x y)) := by
  constructor
  · intro _
    obtain ⟨z,e⟩ := hp.point y
    refine ⟨⟨z.val,?_,?_⟩,rfl⟩
    · change E.map (Right.initial 0).op z.val = E.map (down 0).op x
      rw [initial_face,show down 0 = 𝟙 _ from by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _,
        op_id,FunctorToTypes.map_id_apply]
      exact (source_zero _).symm.trans z.property
    erw [show tip 0 = SimplexCategory.δ 0 from by ext i : 3; fin_cases i; rfl]
    exact e
  intro n w _ _
  let v := lastShell w
  have g : v.start = x := by
    rw [← v.start_eq (Fin.last _),Fin.succ_last]
    change Shell.source E n (lastFaces w (Fin.last _)) = x
    rw [last_fixed,Shell.source,← FunctorToTypes.map_comp_apply,← op_comp]
    exact point_zero x
  have h : Covers (Cylinder.out v.start) := g.symm ▸ hp
  obtain ⟨a,r,s⟩ := h.lift v.rest (v.face 0) v.opposite_face
  have ha := v.recover r s
  have old (j : Fin (n+2)) : E.δ j.castSucc a.val = (w.face j).val :=
    (ha _).trans (last_old w j)
  refine ⟨⟨a.val,?_,?_⟩,?_,rfl⟩
  · erw [initial_face]; exact (ha _).trans (last_fixed w)
  · have j : tip n ≫ SimplexCategory.δ (0 : Fin (n+2)).castSucc = tip (n+1) := by
      rw [← Lifting.extend_face]; ext t : 3; exact Right.extend_tip _
    change E.map (tip (n+1)).op a.val = y
    rw [← j,op_comp,FunctorToTypes.map_comp_apply]
    exact (congrArg (E.map (tip n).op) (old 0)).trans (w.face 0).property.2
  intro j
  apply Subtype.ext
  rw [← right_face]
  exact old j

theorem initial_of_left [SSet.Quasicategory E] (h : ∀ y, Cylinder.Shrinks (Cylinder.Mapped x y)) :
    RightInitial x := ⟨inferInstance,fun y => (right_out (covers_out h) y).up unit_contracts⟩

theorem every (y : (full X) _⦋0⦌) :
    Cylinder.Shrinks (Cylinder.Mapped (root X) y) := by
  let Z := simplicialNerveVertices y.tip
  have h : y.tip = peak Z 0 := simplicialNerveVertices.injective rfl
  exact fixed_target Z X ⟨y,h⟩

theorem colimit : IsColimitVertex (strictStages X) (root X) := initial_of_left (every X)

theorem right_contractible (y : (full X) _⦋0⦌) :
    Reflection.contracts (Right.space (root X) y) := (colimit X).2 y

end GLCFoundations.FieldStages.Weights.Transport
