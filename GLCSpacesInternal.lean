import GLCSpacesProduct
import Mathlib.CategoryTheory.Closed.Enrichment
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

/-- Use the pinned presheaf exponential with the pointwise cartesian tensor. -/
scoped instance closed : MonoidalClosed SSet.{u} :=
  FunctorToTypes.monoidalClosed.{u,0,0} (C := SimplexCategoryᵒᵖ)

abbrev maps (X Y : SSet.{u}) := (ihom X).obj Y

abbrev restrict (j : Z ⟶ X) (Y : SSet.{u}) : maps X Y ⟶ maps Z Y :=
  (MonoidalClosed.pre j).app Y

theorem internal_kan (X Y : SSet.{u}) [SSet.KanComplex Y] :
    SSet.KanComplex (maps X Y) := by
  apply kan_of_horns
  intro n k a
  obtain ⟨g,h⟩ := absolute k (MonoidalClosed.uncurry a)
  refine ⟨MonoidalClosed.curry g,MonoidalClosed.uncurry_injective ?_⟩
  rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry,h]

open SSet.modelCategoryQuillen in
/-- Restriction to any monomorphism is a Kan fibration for a Kan target. -/
theorem restriction_fibration (j : Z ⟶ X) [Mono j] (Y : SSet.{u}) [SSet.KanComplex Y] :
    HomotopicalAlgebra.Fibration (restrict j Y) := by
  rw [fibration_iff]
  intro U V f hf
  simp only [J,MorphismProperty.iSup_iff] at hf
  obtain ⟨n,⟨k⟩⟩ := hf
  constructor
  intro a b sq
  have e := congrArg MonoidalClosed.uncurry sq.w
  rw [restrict,MonoidalClosed.uncurry_pre_app,MonoidalClosed.uncurry_natural_left] at e
  obtain ⟨g,h,l⟩ := product_lift j k (MonoidalClosed.uncurry a) (MonoidalClosed.uncurry b) e
  refine CommSq.HasLift.mk' ⟨MonoidalClosed.curry g,MonoidalClosed.uncurry_injective ?_,
    MonoidalClosed.uncurry_injective ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left,MonoidalClosed.uncurry_curry,h]
  rw [restrict,MonoidalClosed.uncurry_pre_app,MonoidalClosed.uncurry_curry,l]

/-- Actual cartesian evaluation, with argument first. -/
abbrev eval (X Y : SSet.{u}) : X ⊗ maps X Y ⟶ Y := (ihom.ev X).app Y

theorem comp_eval (X Y Z : SSet.{u}) :
    X ◁ MonoidalClosed.comp X Y Z ≫ eval X Z =
      (α_ X (maps X Y) (maps Y Z)).inv ≫ eval X Y ▷ maps Y Z ≫ eval Y Z := by
  rw [eval,← MonoidalClosed.uncurry_eq, MonoidalClosed.comp_eq,MonoidalClosed.uncurry_curry,
    MonoidalClosed.compTranspose_eq]

theorem eval_comp {m : SimplexCategoryᵒᵖ} (x : X.obj m) (f : (maps X Y).obj m)
    (g : (maps Y Z).obj m) :
    (eval X Z).app m (x,(MonoidalClosed.comp X Y Z).app m (f,g)) =
    (eval Y Z).app m ((eval X Y).app m (x,f),g) :=
  congrFun (NatTrans.congr_app (comp_eval X Y Z) m) (x,f,g)

end GLCFoundations.Spaces
