import GLCTailChartSequence
import GLCTailChartSigned
import GLCTailChartParallel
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

open scoped LinearPost FieldStages.Weights
open LinearPost
open FieldStages.Weights (Ch ambient)
open FieldStages.Weights.Telescope (both_left both_right)
variable {J F : Type} [Field F] {D : shape (Site J) ⟶ ambient F} (A : Ch F) (z : ConeData D 0)
local notation "U" => LinearPost.nerve F
open Spaces (applyCone)

/-- The same full cocone has the signed telescope as exact restriction.
The comparison covers all outgoing right spaces, including targets that
are not strict. At the same time the strict chart legs fit a sequence. -/
theorem resolved (d : shape (Site J) ⟶ ambient F) (g : PerfectNerve.Good A) :
    ∃ (x : ConeData d 0) (p : ∀ n, Choice A x n) (L : ℕ ⥤ Obj F) (c : Cocone L),
      (drop d).app (op ⦋0⦌) x = FieldStages.Weights.Telescope.Coherent.chosen (tail d) ∧
      IsColimitVertex d x ∧
      IsColimitVertex (d ≫ Spaces.toSpaces A) (applyCone (Spaces.toSpaces A) x) ∧
      (∀ y : ConeData (d ≫ Spaces.toSpaces A) 0,
        Covers (Maps.act (drop (d ≫ Spaces.toSpaces A)) (applyCone (Spaces.toSpaces A) x) y)) ∧
      ∀ n, edge (L.map (homOfLE (Nat.le_succ n))) = edge (transition (cell A x n)) ∧
        edge (c.ι.app n) = edge (p n).h := by
  letI := Spaces.quasicategory.{0}
  obtain ⟨x,e⟩ := exists_extension d
  obtain ⟨a,b⟩ := of_extension d x e
  obtain ⟨p⟩ := simultaneous A x
  obtain ⟨L,c,h⟩ := assemble A x p
  exact ⟨x,p,L,c,e,a,b A g,outgoing _ _,h⟩

end GLCFoundations.TailChart
