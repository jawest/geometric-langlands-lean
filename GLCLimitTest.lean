import GLCLimitCompare
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact
open scoped Classical
open CochainComplex CoherentNerve
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ j, F j ⟶ F (j+1))
local notation "K" => HomotopyCategory (Mod k) (ComplexShape.up ℤ)
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
variable {X : HomotopyCategory (Mod k) (ComplexShape.up ℤ)}
variable {A B U V W : Ch k} (n : ℕ)
open Opposite SimplicialModule

/-- Forgetting the ordinary colimit gives a colimit of underlying simplicial sets. -/
def erasedColimit (A : Ch k) :
    IsColimit ((forgetToSSet k).mapCocone (colimit.cocone (spaces f A))) := by
  letI := preservesSmallestFilteredColimits_of_preservesFilteredColimits (forget (Mod k))
  letI : PreservesColimitsOfShape ℕ (forgetToSSet k) := by
    apply preservesColimitsOfShape_of_evaluation
    intro j
    exact inferInstanceAs (PreservesColimitsOfShape ℕ
      ((evaluation SimplexCategoryᵒᵖ (Mod k)).obj j ⋙ forget (Mod k)))
  exact isColimitOfPreserves (forgetToSSet k) (colimit.isColimit _)

def fromStage (A : Ch k) (i : ℕ) (x : mappingHomology k n A (F i)) : hom n (direct f A) :=
  (effect n (colimit.ι (spaces f A) i)).hom x

theorem fromStage_value (a : PerfectNerve.Good A) (i : ℕ)
    (x : mappingHomology k n A (F i)) :
    (afterColimit f n a).hom.hom (fromStage f n A i x) =
      (push n A (legMap f i)).hom x :=
  congrArg (fun g => ModuleCat.Hom.hom g x) (after_leg f n a i)

theorem fromStage_ne (a : PerfectNerve.Good A) (i : ℕ)
    (x : mappingHomology k n A (F i)) (h : (push n A (legMap f i)).hom x ≠ 0) :
    fromStage f n A i x ≠ 0 := by
  intro e
  apply h
  exact (fromStage_value f n a i x).symm.trans
    ((congrArg (afterColimit f n a).hom.hom e).trans (map_zero _))

namespace Example

def image (i : ℕ) : hom 1 (direct addLine source) :=
  fromStage addLine 1 source (i+1) (next i)

theorem image_value (i : ℕ) :
    (afterColimit addLine 1 (line_good 0)).hom.hom (image i) = witness i :=
  fromStage_value addLine 1 (line_good 0) (i+1) (next i)

theorem image_ne (i : ℕ) : image i ≠ 0 :=
  fromStage_ne addLine 1 (line_good 0) (i+1) (next i) (nonzero i)

/-- The ordinary simplicial colimit has a new normalized class at each
step. For the infinite telescope source even the identity class is missed. -/
theorem regression :
    Cocones.IsColimitVertex (extended addLine) (Ordinal.chosen addLine) ∧
    (∀ i, PerfectNerve.Good (tower i)) ∧
    (∀ i, image i ≠ 0 ∧
      (afterColimit addLine 1 (line_good 0)).hom.hom (image i) = witness i ∧
      ∀ x, (push 1 source (legMap addLine i)).hom x ≠ witness i) ∧
    ¬ PerfectNerve.Good T ∧
    (∀ i x, (push 0 T (legMap addLine i)).hom x ≠ normalizedId ℚ T) ∧
    ¬ Nonempty (IsColimit (cone addLine 0 T)) :=
  ⟨Ordinal.universal addLine,tower_good,fun i => ⟨image_ne i,image_value i,outside i⟩,
    infinite,missed_id,fails_colimit⟩

end Example

end GLCFoundations.FieldStages.Weights.Telescope.Compact
