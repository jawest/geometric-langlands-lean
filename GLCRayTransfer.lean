import GLCRayModel
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Ray
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
open scoped Classical SSet.modelCategoryQuillen
open Straight
variable {X Y P Q : SSet.{u}} {t s : SimplexCategoryᵒᵖ}
variable {D E : ℕ ⥤ SSet.{u}}

open scoped FieldStages.Weights LinearPost
open LinearPost CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope
open SimplicialModule (underlying underlyingMap)
variable {F : Type} [Field F] (A : Ch F) (d : naturals ⟶ ambient F)

def joinSquares : Tiles (splitting A d) (plain (kanCone A d)) (imageTracks A d) where
  w i := tile (legAt A d i) (legAt A d (i+1)) (store A d i)
  zero i := (sides _ _ _ (data_exists A d i).choose_spec.2.1).1
  one i := by
    have h := (sides _ _ _ (data_exists A d i).choose_spec.2.1).2.1
    refine h.trans ?_
    have r := (data_exists A d i).choose_spec.2.2.1
    refine Eq.trans ?_ (congrArg (fun v => underlyingMap (PathRect.proj (legAt A d i)) ▷ I ≫ v) r)
    dsimp only
    rw [← Category.assoc,← MonoidalCategory.comp_whiskerRight]
    rfl
  glue i := by
    have a := (sides _ _ _ (data_exists A d i).choose_spec.2.1).2.2.2
    have b := (sides _ _ _ (data_exists A d (i+1)).choose_spec.2.1).2.2.1
    rw [east]
    exact a.trans (congrArg (fun v => underlyingMap (link A d i) ▷ I ≫ v) b.symm)

theorem compare (Z : Kan.{0}) :
    Hom (Bridge.image (short (kanCone A d)) Z)
      ((imageTracks A d).compare Z.val ≫ pull (projection A d) Z.val) := by
  rw [readings]
  exact (joinSquares A d).homotopy _

theorem transfer (h : PerfectNerve.Good A) :
    IsColimitVertex (seq (models A d ⋙ forget F)) (full (kanCone A d)) := by
  apply universal (kanCone A d)
  intro Z
  letI := Z.kan
  exact (joinSquares A d).transfer Z.val (Straight.coherent A d h Z.val).1

end GLCFoundations.Spaces.Ray
