import GLCDualApex
import GLCDualShape

/-! # Distinct fillings with the same rim, and the sign of opposite squares -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cones
open Right (arr)
open Span (reverse turn turn_comp turn_turn turn_id)
open Span.Under (RightInitial)
open Reflection (reverse_face reverse_quasi unreverse)
variable {m n p q : ℕ} {X Y K L S : SSet.{u}}


namespace Triangles
open Cocones.Rational (rim doubleDiagram left_triangle right_triangle triangleDiagram flat)
open Square.Rational (N coefficient)
local instance : SSet.Quasicategory N := mappingNerve_quasicategory ℚ

abbrev first := SSet.yonedaEquiv (Limits.pushout.inl rim rim)
abbrev second := SSet.yonedaEquiv (Limits.pushout.inr rim rim)

/-- In every cone, the two mixed tetrahedra are distinguished by their back faces. -/
theorem distinguish (z : Data doubleDiagram 0) : z.cells 2 first ≠ z.cells 2 second := by
  intro e
  have k := (z.diagram 2 first).symm.trans
    ((congrArg (N.map (Cocones.back 0 2).op) e).trans (z.diagram 2 second))
  unfold first second at k
  rw [← SSet.yonedaEquiv_comp,← SSet.yonedaEquiv_comp,left_triangle,right_triangle,
    triangleDiagram,flat,Equiv.apply_symm_apply,Equiv.apply_symm_apply] at k
  exact Cocones.Rational.distinct k

theorem regression :
    (∃ x : Data doubleDiagram 0, IsLimitVertex doubleDiagram x ∧
      (∀ y : (over doubleDiagram) _⦋0⦌, Reflection.contracts (Reflection.incoming y x)) ∧
      x.cells 2 first ≠ x.cells 2 second) ∧
    Cocones.Assembly.HasColimit doubleDiagram ∧
    SSet.yonedaEquiv Cocones.Assembly.Triangles.firstPiece ∈ N.nonDegenerate 2 ∧
    coefficient 1 = 1 ∧
    ¬ ∃ z : (Cocones.under doubleDiagram) _⦋0⦌,
      (Cocones.restrict _ left_triangle).app _ z = Cocones.lastCone triangleDiagram ∧
      (Cocones.restrict _ right_triangle).app _ z = Cocones.lastCone flat := by
  obtain ⟨x,hx⟩ := field_limit ℚ doubleDiagram (shape_finite (IsPushout.of_hasPushout rim rim))
  exact ⟨⟨x,hx,hx.2,distinguish x⟩,Cocones.Assembly.Triangles.regression⟩

open SquareTotal.Rational (square value two faces)

theorem track_test :
    Square.lo (flipSquare (square 1 2)) = (two 1 2).lo ∧
    Square.hi (flipSquare (square 1 2)) = (two 1 2).hi ∧
    value 1 2 = -1 ∧ Square.IsPushout (flipSquare (square 1 2)) ∧
    ¬ Square.IsPushout (flipSquare (square 1 1)) := by
  rw [flip_pushout,flip_pushout]
  obtain ⟨s,_,_,q,_,h⟩ := SquareTotal.Rational.sign_test
  exact ⟨(flip_low _).trans (faces 1 2).1,(flip_high _).trans (faces 1 2).2,s,q,h⟩

end Triangles
end GLCFoundations.CoherentNerve.Cones
