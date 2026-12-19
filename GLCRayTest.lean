import GLCRayTransfer
import GLCRaySigned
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
open TailChart (Site tail)

theorem model_edges {J : Type} (G : FilteredField.shape (Site J) ⟶ ambient F)
    (x : ConeData G 0) (e : (TailChart.drop G).app (op ⦋0⦌) x = Coherent.chosen (tail G))
    (p : ∀ n, TailChart.Choice A x n) (n : ℕ) :
    edge ((models A (tail G)).map (homOfLE (Nat.le_succ n))) =
      edge (TailChart.transition (TailChart.cell A x n)) ∧
    edge ((cone A (tail G)).ι.app n) = edge (p n).h := by
  have r : TailChart.cell A x n = old A (tail G) n :=
    (by
      change (toModules A).app (op ⦋2⦌) (((TailChart.drop G).app (op ⦋0⦌) x).cells.app _
        (FieldStages.Weights.Telescope.Ordinal.interval (Nat.le_succ n))) = _
      rw [e])
  have s := (data_exists A (tail G) n).choose_spec.2.2.2
  constructor
  · unfold models
    rw [r,Functor.ofSequence_map_homOfLE_succ]
    exact s.1
  refine s.2.trans ?_
  rw [← r,(TailChart.faces A x n).1,ChartColimit.diagonal (p n)]

/-- Full initiality of the two actual cocones for the same signed telescope.
The strict sequence is the model satisfying the earlier assembly equations. -/
theorem both_initial (g : PerfectNerve.Good A) :
    IsColimitVertex (Spaces.diagram A d) (Spaces.cocone A d) ∧
    IsColimitVertex (seq (models A d ⋙ forget F)) (full (kanCone A d)) :=
  ⟨Bridge.sequential A d g,transfer A d g⟩

theorem identify_image {K : Kan.{0}} (b : Bridge.Data (Bridge.steps A d) 0)
    (e : Bridge.apex b = K) (T : Tracks (DSeq A d) K.val)
    (h : ∀ l, MonoidalClosed.uncurry
      (Bridge.track b l ≫ FieldStages.Weights.relabel rfl e) = T.atStep l)
    (Z : Kan.{0}) : HEq (Bridge.image b Z) (T.compare Z.val) := by
  subst K
  exact heq_of_eq (Bridge.match_image A d b Z T (fun l => h l))

theorem source_image (Z : Kan.{0}) :
    HEq (Bridge.image (Bridge.root A d) Z) ((imageTracks A d).compare Z.val) :=
  identify_image A d _ (Bridge.root_apex A d) _ (Bridge.track_film A d) Z

theorem target_comparison (Z : Kan.{0}) :
    EquivMap (pull (projection A d) Z.val) ∧
    Hom (Bridge.image (short (kanCone A d)) Z)
      ((imageTracks A d).compare Z.val ≫ pull (projection A d) Z.val) := by
  letI := Z.kan
  exact ⟨(splitting A d).equivalent _,compare A d Z⟩

end GLCFoundations.Spaces.Ray
