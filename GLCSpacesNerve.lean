import GLCSpacesInternal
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

/-- Kan simplicial sets in a fixed universe, with all simplicial maps. -/
structure Kan where
  val : SSet.{u}
  kan : SSet.KanComplex val

instance category : Category.{u} Kan.{u} where
  Hom A B := A.val ⟶ B.val
  id A := 𝟙 A.val
  comp f g := f ≫ g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- Restrict Mathlib's closed self-enrichment to the full subcategory. -/
instance enrichment : SimplicialCategory Kan.{u} where
  Hom A B := maps A.val B.val
  id A := MonoidalClosed.id A.val
  comp A B C := MonoidalClosed.comp A.val B.val C.val
  id_comp A B := MonoidalClosed.id_comp A.val B.val
  comp_id A B := MonoidalClosed.comp_id A.val B.val
  assoc A B C D := MonoidalClosed.assoc A.val B.val C.val D.val
  homEquiv {A B} := MonoidalClosed.curryHomEquiv' (X := A.val) (Y := B.val)
  homEquiv_id A := MonoidalClosed.curry'_id A.val
  homEquiv_comp {A B C} := MonoidalClosed.curry'_comp (X := A.val) (Y := B.val) (Z := C.val)

theorem locally_kan (A B : Kan.{u}) : SSet.KanComplex (sHom A B) := by
  letI := B.kan
  exact internal_kan A.val B.val

abbrev nerve := SimplicialNerve Kan.{u}

theorem quasicategory : SSet.Quasicategory nerve.{u} :=
  simplicialNerve_quasicategory locally_kan

universe v
variable {C D : Type v} [Category.{u} C] [SimplicialCategory C]
  [Category.{u} D] [SimplicialCategory D]

/-- Postcomposition by an enriched functor on every simplex. -/
def onNerve (G : EnrichedFunctor SSet.{u} C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app _ x := EnrichedFunctor.comp SSet x G
  naturality _ _ _ := rfl

end GLCFoundations.Spaces
