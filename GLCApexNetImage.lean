import GLCApexNetPlan
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 750000
noncomputable section
universe u
namespace GLCFoundations.ApexNet
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open Span.Under (D drop D_face)
open Neighborhood (Window)
open Cylinder (Cell)
variable {K S P X : SSet.{u+1}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {d : K ⟶ S} {x : Local d} {p : P ⟶ Index K}

def Local.image (x : Local d) (f : S ⟶ X)
    (h : ∀ i, IsColimitVertex _ (Spaces.applyCone f (x.atW i))) : Local (d ≫ f) where
  atW i := Spaces.applyCone f (x.atW i)
  initial := h

namespace Plan

variable (a : Plan x p) (f : S ⟶ X)
  (h : ∀ i, IsColimitVertex _ (Spaces.applyCone f (x.atW i)))

/-- A test preserving the local colimits carries all flag comparisons
at once, without any fresh transition choices in the target. -/
def image : Plan (x.image f h) p where
  val z i l := Spaces.applyCone f (a.val z i l)
  lower z := fun e l => congrArg (Spaces.applyCone f) (a.lower z e l)
  nat θ z i l := (congrArg (Spaces.applyCone f) (a.nat θ z i l)).trans
    (FunctorToTypes.naturality _ _ (Spaces.push f _) θ _)
  base z i l := congrArg (Spaces.applyCone f) (a.base z i l)

theorem image_apex : (a.image f h).apex = a.apex ≫ f := rfl

end Plan

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] (D : K ⟶ ambient k)

def resolution (i : Window K) := (Neighborhood.local_test i k).choose

def vertices : Local D where
  atW i := RayCone.colimitCone (resolution (k:=k) i) _
  initial i := ((Neighborhood.local_test i k).choose_spec D).1

theorem preserved (A : Ch k) (h : PerfectNerve.Good A) (i : Window K) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) ((vertices D).atW i)) :=
  (((Neighborhood.local_test i k).choose_spec D).2 A h).2.1

/-- A single coherent diagram of apices on the entire neighborhood nerve,
with actual comparison cocones on every flag. -/
def comparison : Plan (vertices D) (𝟙 (Index K)) := Plan.choose _ _

def tested (A : Ch k) (h : PerfectNerve.Good A) :=
  (comparison D).image (Spaces.toSpaces A) (preserved D A h)

theorem test_apex (A : Ch k) (h : PerfectNerve.Good A) :
    (tested D A h).apex = (comparison D).apex ≫ Spaces.toSpaces A := rfl

end GLCFoundations.ApexNet
