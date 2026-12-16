import GLCAssembleFinite

/-! # The two triangles with incompatible last cocones do have a colimit

The boundary colimit comes from the dimension induction. Both arrows
into the restricted last cocones are chosen there, then their images
are pushed out in the rational mapping nerve.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {n m : ℕ} {X Y B S P T : SSet.{u}}

namespace Triangles
open Square.Rational (N coefficient)
open Rational (rim triangleDiagram flat doubleDiagram left_triangle right_triangle)
local instance : SSet.Quasicategory N := mappingNerve_quasicategory ℚ

abbrev firstPiece := Limits.pushout.inl rim rim ≫ doubleDiagram
abbrev secondPiece := Limits.pushout.inr rim rim ≫ doubleDiagram

theorem tracks :
    ∃ (b : (under (rim ≫ firstPiece)) _⦋0⦌)
      (c : Comparisons (IsPushout.of_hasPushout rim rim) doubleDiagram
        (lastCone firstPiece) (lastCone secondPiece) b)
      (Q : Square.Diagram N) (a : Square.Starts Q c.frame.f c.frame.g)
      (w : c.frame.bridge _⦋0⦌),
      IsColimitVertex _ b ∧ Square.IsPushout Q ∧ c.frame.toSpan.app _ w = Square.cocone a ∧
      IsColimitVertex doubleDiagram (c.frame.toGlued.app _ w) := by
  obtain ⟨b,hb⟩ := boundary_colimit (StableSquare.span ℚ) (StableSquare.criterion ℚ).initial
    (rim ≫ firstPiece)
  obtain ⟨c⟩ := comparisons (IsPushout.of_hasPushout rim rim) doubleDiagram
    (lastCone firstPiece) (lastCone secondPiece) b hb
  obtain ⟨Q,a,hq⟩ := StableSquare.span ℚ _ _ c.same_source
  obtain ⟨w,e,_,h⟩ := c.assemble (simplex_colimit _) (simplex_colimit _) hb Q a hq
  exact ⟨b,c,Q,a,w,hb,hq,e,h⟩

theorem regression :
    HasColimit doubleDiagram ∧
    SSet.yonedaEquiv firstPiece ∈ N.nonDegenerate 2 ∧ coefficient 1 = 1 ∧
    ¬ ∃ z : (under doubleDiagram) _⦋0⦌,
      (restrict _ left_triangle).app _ z = lastCone triangleDiagram ∧
      (restrict _ right_triangle).app _ z = lastCone flat := by
  obtain ⟨_,_,_,_,_,_,_,_,e⟩ := tracks
  refine ⟨⟨_,e⟩,?_,Square.Rational.coefficient_eq 1,Lifting.Parallel.incompatible_choices.2⟩
  rw [firstPiece,left_triangle,triangleDiagram,Equiv.apply_symm_apply]
  exact Rational.genuine

end Triangles
end GLCFoundations.CoherentNerve.Cocones.Assembly
