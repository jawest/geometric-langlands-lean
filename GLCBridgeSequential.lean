import GLCBridgeIdentify
import GLCBridgeImage
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
open FieldStages.Weights
open FieldStages.Weights.Telescope
open Straight (original imageTracks)
open SimplicialModule
variable {k : Type u} [Field k] (A : Ch k) (D : naturals ⟶ ambient k)

/-- The exact comparison obtained by cutting flags is the one established
using the signed telescope. No strictification of the input diagram. -/
theorem universal (h : PerfectNerve.Good A) : Universal (root A D) := by
  refine universal_of_tracks A D (root A D) (root_apex A D) (imageTracks A D) (track_film A D) ?_
  intro Y
  letI := Y.kan
  exact (Straight.coherent A D h Y.val).1

theorem spine_initial (h : PerfectNerve.Good A) :
    IsColimitVertex (Bridge.sequence (steps A D)) (root A D) :=
  initiality (universal A D h)

theorem compare_right (h : PerfectNerve.Good A) (d : Data (steps A D) 0) :
    ∃ u : Maps (root A D) d ⟶ large (Fiber (root A D) d),
      (∀ z, u.app (op ⦋0⦌) z = vertex (root A D) d z) ∧ Straight.EquivMap u := by
  obtain ⟨u,v,hu,_,e,g⟩ := right_fiber (universal A D h) d
  exact ⟨u,hu,v,e,g⟩

/-- Mapping from a perfect source preserves this colimit of every coherent
ordinal diagram. Both diagram and cocone are images under the enriched
representable and the colimit criterion uses all right mapping spaces. -/
theorem sequential (h : PerfectNerve.Good A) :
    IsColimitVertex (Spaces.diagram A D) (Spaces.cocone A D) := by
  letI := Spaces.quasicategory.{u}
  exact (Ordinal.initial_iff (spine_diagram A D) (Spaces.cocone A D)).mpr (spine_initial A D h)

theorem restricted (h : PerfectNerve.Good A) :
    IsColimitVertex (Telescope.sequence (Coherent.stepMap D) ≫ toSpaces A)
        ((Cocones.restrict inclusion (Spaces.spine_eq A D)).app _ (Spaces.cocone A D)) :=
  (Spaces.spine_iff A D).mp (sequential A D h)

end GLCFoundations.Spaces.Bridge
