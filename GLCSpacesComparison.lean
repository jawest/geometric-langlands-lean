import GLCSpacesSequence
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open CoherentNerve
open FieldStages.Weights FieldStages.Weights.Telescope
open SimplicialModule
variable {k : Type u} [Field k] (A : Ch k) (d : naturals ⟶ ambient k) {i j : ℕ}

theorem spine_eq : inclusion ≫ diagram A d = sequence (Coherent.stepMap d) ≫ toSpaces A := by
  rw [diagram,← Category.assoc,Coherent.spine_eq]

/-- The exact residual universal property, reduced to the consecutive edges. -/
theorem spine_iff :
    Cocones.IsColimitVertex (diagram A d) (Spaces.cocone A d) ↔
      Cocones.IsColimitVertex (sequence (Coherent.stepMap d) ≫ toSpaces A)
        ((Cocones.restrict inclusion (spine_eq A d)).app _ (Spaces.cocone A d)) := by
  letI := quasicategory.{u}
  exact Ordinal.initial_iff (spine_eq A d) _

/-- Uncurry the actual path in the image triangle. -/
def film (h : i ≤ j) : sHom A (Coherent.obj d i) ⊗ I ⟶ sHom A (Coherent.apex d) :=
  MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (path A d h))

theorem film_eq (h : i ≤ j) :
    film A d h = Compact.Reedy.film A (Coherent.path d h) := by
  let x := Coherent.path d h
  have e : SSet.yonedaEquiv.symm (path A d h) =
      SSet.yonedaEquiv.symm x ≫ action A (Coherent.obj d i) (Coherent.apex d) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply,path_post]
  refine (congrArg MonoidalClosed.uncurry e).trans ?_
  rw [MonoidalClosed.uncurry_natural_left,action,MonoidalClosed.uncurry_curry]
  rfl

theorem consecutive (i : ℕ) :
    Compact.Reedy.track (Coherent.stepMap d) A i ≫
      underlyingMap (Compact.Reedy.evaluate (Coherent.stepMap d) A) =
        film A d (Nat.le_succ i) := by
  rw [film_eq,Compact.Reedy.evaluate_track]

open SSet.modelCategoryQuillen in
theorem stage_fibration {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1)) (i : ℕ) (Y : Kan.{u}) :
    HomotopicalAlgebra.Fibration
      (Spaces.restrict ((Compact.Reedy.diagram f A).map (homOfLE (Nat.le_succ i))) Y.val) := by
  letI := Compact.Reedy.cofibration f A i
  letI := Y.kan
  exact restriction_fibration _ _

end GLCFoundations.Spaces
