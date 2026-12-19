import GLCTailChartRestriction
import GLCBridgeSequential
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope
open Spaces (applyCone)
variable {J F : Type} [Field F] (d : shape (Site J) ⟶ ambient F)

theorem exists_extension :
    ∃ z : ConeData d 0, (drop d).app (op ⦋0⦌) z = Coherent.chosen (tail d) := by
  letI : SSet.Quasicategory (ambient F) := mappingNerve_quasicategory F
  exact (covers d).point _

/-- No countability on the family of parallel arrows. Every lift of the
chosen signed telescope works for all perfect sources at once. -/
theorem of_extension (z : ConeData d 0) (e : (drop d).app (op ⦋0⦌) z = Coherent.chosen (tail d)) :
    IsColimitVertex d z ∧ ∀ A : Ch F, PerfectNerve.Good A →
      IsColimitVertex (d ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) z) := by
  letI : SSet.Quasicategory (ambient F) := mappingNerve_quasicategory F
  letI := Spaces.quasicategory.{0}
  constructor
  · rw [test d,e]
    exact Coherent.universal _
  intro A a
  rw [mapped,e]
  exact Spaces.Bridge.sequential A (tail d) a

theorem preserves (z : ConeData d 0) (a : IsColimitVertex d z)
    (A : Ch F) (g : PerfectNerve.Good A) :
    IsColimitVertex (d ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) z) := by
  letI : SSet.Quasicategory (ambient F) := mappingNerve_quasicategory F
  letI := Spaces.quasicategory.{0}
  obtain ⟨x,e⟩ := exists_extension d
  obtain ⟨u,v⟩ := of_extension d x e
  exact Capped.change _ u a (v A g)

end GLCFoundations.TailChart
