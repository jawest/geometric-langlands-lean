import GLCSubstageTest
open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex.Envelope
open scoped Classical
open CoherentNerve Cocones Cocones.Assembly Cocones.Lifting
open FieldStages.Weights.Telescope.Ordinal
open SimplicialModule.Boundary
variable {n m : ℕ} {S K L E : SSet.{u}} {d : K ⟶ S}
open CoherentNerve.Span (reverse turn turn_turn turn_comp clock)
open Reflection (turn_face reverse_face)
open EndpointPath (I)

def AfterFirst (p : E ⟶ K) : Prop :=
  ∀ {n : ℕ} {i : Fin (n+2)}, 0 < i → ∀ (w : Horn E i) (y : K _⦋n+1⦌),
    (w.map p).Matches y → ∃ x, w.Matches x ∧ p.app _ x = y

theorem flip {p : E ⟶ K} (h : AfterFirst p) : BeforeLast (Cones.revMap p) := by
  intro n i hi w y hy
  let j : Kept i.rev → Kept i := fun a =>
    ⟨a.val.rev,fun e => a.property ((Fin.rev_rev a.val).symm.trans (congrArg Fin.rev e))⟩
  let v : Horn E i.rev := {
    face a := w.face (j a)
    compat := by
      intro a b l f g e
      have r := congrArg (fun x : ⦋l⦌ ⟶ ⦋n+1⦌ => turn x) e
      dsimp only at r
      rw [turn_comp,turn_comp,turn_face,turn_face] at r
      have u := w.compat (j a) (j b) (turn f) (turn g) r
      change E.map (turn (turn f)).op _ = E.map (turn (turn g)).op _ at u
      rw [turn_turn,turn_turn] at u
      exact u }
  have r : (v.map p).Matches y := by
    intro a
    have u := hy (j a)
    rw [reverse_face] at u
    simpa only [j,Fin.rev_rev] using u
  obtain ⟨x,hx,e⟩ := h (by simpa using Fin.rev_lt_rev.mpr hi) v y r
  refine ⟨x,fun a => ?_,e⟩
  rw [reverse_face]
  have t : a.val.rev ≠ i.rev := fun e => a.property (Fin.rev_injective e)
  exact (hx ⟨_,t⟩).trans (congrArg w.face (Subtype.ext (Fin.rev_rev a.val)))

end GLCFoundations.FiniteSubcomplex.Envelope
