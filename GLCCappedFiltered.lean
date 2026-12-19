import GLCCappedProduct

/-! Coherent diagrams on the nerve of a small filtered category
with countably many arrows. No strict functor lifting the diagram is used. -/
open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Capped
open CoherentNerve CoherentNerve.Cocones
open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
theorem restrict_both {J : Type u} [SmallCategory J] {S T : SSet.{u+1}}
    [SSet.Quasicategory S] [SSet.Quasicategory T] (g : shape J ⟶ S) (p : S ⟶ T)
    {x : ConeData (forgetTime J ≫ g) 0}
    (i : IsColimitVertex (forgetTime J ≫ g) x)
    (j : IsColimitVertex ((forgetTime J ≫ g) ≫ p) (Spaces.applyCone p x)) :
    ∃ y : ConeData g 0, IsColimitVertex g y ∧
      IsColimitVertex (g ≫ p) (Spaces.applyCone p y) :=
  ⟨_,restrict_initial g i,restrict_initial (g ≫ p) (x := Spaces.applyCone p x) j⟩

variable {J : Type u} [SmallCategory J] [IsFiltered J] [Countable (Ar J)]
variable {k : Type u} [Field k] {A : Ch k} (g : shape J ⟶ ambient k)

/-- The extra time coordinate allows fresh tips even if J has just one
object. Restrict the same cocone twice, before and after mapping. -/
theorem exists_preserved (good : PerfectNerve.Good A) :
    ∃ x : ConeData g 0, IsColimitVertex g x ∧
      IsColimitVertex (g ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  letI := countable (J := J)
  obtain ⟨x,i,j⟩ := unbounded (noTop J) (forgetTime J ≫ g) good
  exact restrict_both g (Spaces.toSpaces A) i j

/-- The contractions are those of outgoing right mapping spaces
in the full cocone category of the actual mapped diagram. -/
theorem filtered (good : PerfectNerve.Good A) {x : ConeData g 0} (h : IsColimitVertex g x) :
    IsColimitVertex (g ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨_,i,j⟩ := exists_preserved g good
  exact change _ i h j

end GLCFoundations.FilteredField.Capped
