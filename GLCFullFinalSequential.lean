import GLCFullFinalProduct
import GLCBridgeSequential
import GLCEnvelopePerfect

/-! Automatic preservation for arbitrary coherent diagrams with a
sequential final row. No factorization of the diagram is assumed. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal.Sequential
open CoherentNerve Cocones FieldStages.Weights FieldStages.Weights.Telescope
open FiniteSubcomplex DirectFinal TerminalRow
open scoped FieldStages.Weights
open FilteredField (shape)

/-- Exact restriction to the chosen telescope and preservation of every
universal cocone by every perfect probe. -/
theorem along {K : SSet.{u+1}} {k : Type u} [Field k]
    {r : naturals.{u+1} ⟶ K} (a : FinalSections r) (D : K ⟶ ambient k) :
    (∃ x : ConeData D 0, (restrict r rfl).app _ x = Coherent.chosen (r ≫ D) ∧
      IsColimitVertex D x) ∧
    ∀ x : ConeData D 0, IsColimitVertex D x →
      ∀ A : Ch k, PerfectNerve.Good A →
        IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  obtain ⟨z,e⟩ := (coversOfSections (c := D) a rfl).point (Coherent.chosen (r ≫ D))
  have hz : IsColimitVertex D z := by
    apply (detectSections a rfl z).mpr
    rw [e]
    exact Coherent.universal _
  refine ⟨⟨z,e,hz⟩,fun x hx A good => ?_⟩
  apply Envelope.transfer (Spaces.toSpaces A) hz hx
  apply (detectSections a rfl _).mpr
  have h := congrArg (fun y : ConeData (r ≫ D) 0 => Spaces.applyCone (Spaces.toSpaces A) y) e
  apply (iff_of_eq (congrArg (IsColimitVertex ((r ≫ D) ≫ Spaces.toSpaces A)) h)).mpr
  exact Spaces.Bridge.sequential A (r ≫ D) good

variable {C : Type} [SmallCategory C] {t : C} {F : Type} [Field F]

/-- An arbitrary small terminal factor is allowed, even if it is
uncountable and has distinct parallel arrows. -/
theorem product (h : IsTerminal t) (D : shape (ℕ × C) ⟶ ambient F) :
    (∃ x : ConeData D 0, (restrict (row ℕ t) rfl).app _ x = Coherent.chosen (row ℕ t ≫ D) ∧
      IsColimitVertex D x) ∧
    ∀ x : ConeData D 0, IsColimitVertex D x →
      ∀ A : Ch F, PerfectNerve.Good A →
        IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) :=
  along (sections h ℕ) D

end GLCFoundations.FullFinal.Sequential
