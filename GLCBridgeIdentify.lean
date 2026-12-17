import GLCBridgeFlag

/-! The two-element flag through the middle vertex measures the actual adjacent triangle in the image of the telescope. -/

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

theorem triangle_eq (l : ℕ) :
    (Bridge.extract (root A D) l).val = Spaces.triangle A D (Nat.le_succ l) :=
  congrArg ((Spaces.cocone A D).cells.app (op ⦋1⦌)) (Ordinal.adjacent_index l).symm

theorem track_path (l) :
    Right.move rfl (root_apex A D) ((track (root A D) l).app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌))) =
    Spaces.path A D (Nat.le_succ l) :=
  read_flag (root A D) l (Spaces.triangle A D (Nat.le_succ l)) (triangle_eq A D l) (root_apex A D)
    (congrArg (fromSource A).obj (Coherent.src D (Nat.le_succ l)))
    (congrArg (fromSource A).obj (Coherent.dst D (Nat.le_succ l)))

theorem curry_path (a : I ⟶ sHom X Y) (e : Y = Z)
    (p : (sHom X Z) _⦋1⦌)
    (h : Right.move rfl e (a.app (op ⦋1⦌) (ULift.up (𝟙 ⦋1⦌))) = p) :
    MonoidalClosed.uncurry (a ≫ relabel rfl e) =
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm p) := by
  apply congrArg MonoidalClosed.uncurry
  apply SSet.yonedaEquiv.injective
  exact h.trans (SSet.yonedaEquiv.apply_symm_apply p).symm

theorem track_film (l) :
    MonoidalClosed.uncurry (track (root A D) l ≫ relabel rfl (root_apex A D)) =
      (imageTracks A D).atStep l :=
  curry_path (track (root A D) l) (root_apex A D) (Spaces.path A D (Nat.le_succ l)) (track_path A D l)

end GLCFoundations.Spaces.Bridge
