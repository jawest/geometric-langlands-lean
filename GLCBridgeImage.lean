import GLCBridgeSteps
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
theorem match_image (b : Data (steps A D) 0) (Y : Kan.{u})
    (T : Straight.Tracks (original (Coherent.stepMap D) A) (Bridge.apex b).val)
    (h : ∀ l, MonoidalClosed.uncurry (track b l) = T.atStep l) :
    Bridge.image b Y = T.compare Y.val := by
  apply Straight.family_ext
  intro l
  rw [Bridge.image,Straight.watch_pack,Straight.Tracks.watch_compare,← h]
  exact vary _ _ _ _

theorem universal_of_tracks (b : Data (steps A D) 0) (e : Bridge.apex b = X)
    (T : Straight.Tracks (original (Coherent.stepMap D) A) X.val)
    (h : ∀ l, MonoidalClosed.uncurry (track b l ≫ relabel rfl e) = T.atStep l)
    (v : ∀ Y : Kan.{u}, Straight.EquivMap (T.compare Y.val)) : Universal b := by
  subst X
  intro Y
  rw [match_image A D b Y T (fun l => h l)]
  exact v Y

end GLCFoundations.Spaces.Bridge
