import GLCSpanHoInitial
import GLCSpanInitial

/-!
# The cone cocone is initial in the full span undercategory

We use right mapping spaces in the actual quasicategory. The second
result gives ordinary initiality in the homotopy category as well.
-/
open CategoryTheory CategoryTheory.Limits MonoidalCategory Simplicial Opposite SimplicialCategory
open HomologicalComplex CochainComplex
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.ConeTrack
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right CoherentNerve.Span
open CoherentNerve.Span.Under SimplicialModule MappingFiber PathExtension EndpointPath
open scoped ZeroObject
variable {A : Type v} [Category.{u} A] [Preadditive A] (k : Type u) [Field k] [Linear k A]
  {F G : CochainComplex A ℤ} (f : F ⟶ G)
  [HasZeroObject (CochainComplex A ℤ)]

abbrev spanUnder : SSet.{max u v} :=
  letI := mappingSimplicialCategory (A := A) k
  under (edge f) (edge (0 : F ⟶ (0 : CochainComplex A ℤ)))

theorem spanUnder_quasicategory : SSet.Quasicategory (spanUnder k f) := by
  letI := mappingSimplicialCategory (A := A) k
  letI : SSet.Quasicategory (SimplicialNerve (CochainComplex A ℤ)) :=
    mappingNerve_quasicategory k
  exact Under.quasicategory (edge f) (edge (0 : F ⟶ (0 : CochainComplex A ℤ)))

variable [HasHomotopyCofiber f]

abbrev coneCocone : (spanUnder k f) _⦋0⦌ :=
  letI := mappingSimplicialCategory (A := A) k
  Under.vertex (squarePoint k f)

/-- Quasicategorical initiality by the right mapping space criterion. -/
theorem cone_initial : RightInitial (coneCocone k f) :=
  ⟨spanUnder_quasicategory k f,cone_right_contractible k f⟩

/-- Mathlib's categorical initial object in the homotopy category. -/
def cone_ho_initial : IsInitial (Ho.obj (X := spanUnder k f) (coneCocone k f)) :=
  RightInitial.ho (cone_initial k f)

end GLCFoundations.ConeTrack
