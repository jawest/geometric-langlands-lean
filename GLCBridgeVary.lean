import GLCBridgeRight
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

theorem vary (X Y Z : Kan.{u}) (a : I ⟶ sHom X Y) :
    Straight.swap (sHom Y Z) I ≫ (a ▷ _) ≫ sHomComp X Y Z =
    Straight.vary (𝟙 (maps Y.val Z.val)) (MonoidalClosed.uncurry a) := by
  apply Straight.read_inj
  rw [Straight.vary,Straight.read_write,Straight.read,Straight.read,
    MonoidalClosed.uncurry_id_eq_ev,MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  apply NatTrans.ext
  funext t z
  exact eval_comp z.2 (a.app t z.1.2) z.1.1


end GLCFoundations.Spaces.Bridge
