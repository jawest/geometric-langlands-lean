import GLCEqualRectSigned
import GLCEqualRectRecover
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.EqualRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

open PairRect.Sample (arrowAt A signs)
open LinearPost.Signed (track track_injective)
namespace Signed
local notation "N" => LinearPost.nerve ℚ

def input (r : Bool → Bool) (b : Bool) := tile (r b) (signs b)
theorem compatible (r : Bool → Bool) : Compatible (input r) := by
  intro b a
  exact ⟨(faces _ _).1.trans (faces _ _).1.symm,
    (faces _ _).2.1.trans (faces _ _).2.1.symm⟩

theorem equality_path (r : Bool → Bool) (b : Bool) :
    HEq (trianglePath ((N).δ 3 (input r b))) (track (signs b)) := by
  unfold input
  rw [(faces _ _).2.2.2]
  exact heq_of_eq (trianglePath_withPath _ _ _ _)

theorem apex_path (r : Bool → Bool) (b : Bool) :
    HEq (trianglePath ((N).δ 2 (input r b))) (lifted (signs b)) := by
  unfold input
  rw [(faces _ _).2.2.1]
  exact heq_of_eq (trianglePath_withPath _ _ _ _)

theorem arrow (r : Bool → Bool) (b : Bool) :
    (N).δ 2 ((N).δ 3 (input r b)) = edge (arrowAt (r b)) := by
  unfold input
  rw [(faces _ _).2.2.2]
  exact (withPath_faces _ _ _ (ends _ _) _ (loop _).2).1

theorem distinct (r : Bool → Bool) (p : Steps (input r)) : p.j false ≠ p.j true := by
  intro e
  have u := p.remembers (compatible r) e
  have z := (equality_path r false).symm.trans (u.trans (equality_path r true))
  exact (show (1 : ℚ) ≠ -1 by decide) (track_injective (eq_of_heq z))

theorem control : (N).δ 2 ((N).δ 3 (input id false)) ≠ (N).δ 2 ((N).δ 3 (input id true)) ∧
    (N).δ 2 ((N).δ 3 (input (fun _ => false) false)) =
      (N).δ 2 ((N).δ 3 (input (fun _ => false) true)) := by
  rw [arrow,arrow,arrow,arrow]
  exact ⟨fun e => PairRect.Sample.nontrivial (edge_injective e),rfl⟩

end Signed

end GLCFoundations.EqualRect
