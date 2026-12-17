import GLCBridgeSequential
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

namespace Example
open Square.Rational (C side coefficient coefficient_eq)
open FiberCone.Cospan (line)
abbrev input := Coherent.Example.diagram
abbrev diagram := Spaces.diagram line input

theorem first : diagram.app _ Coherent.firstThree = (toSpaces line).app _ (side 1) :=
  congrArg ((toSpaces line).app _) (Coherent.first_value (side 1))

abbrev path := trianglePath ((toSpaces line).app _ (side 1))

/-- Evaluating the path of the image triangle at the identity recovers
the original track, even though all three edges match a strict triangle. -/
theorem read :
    (atId line C).app (op ⦋1⦌) path = trianglePath (C := Ch ℚ) (side 1) :=
  congrFun (NatTrans.congr_app (action_atId line C) (op ⦋1⦌))
    (trianglePath (C := Ch ℚ) (side 1))

theorem moving :
    ¬ ∃ a, path = (sHom ((fromSource line).obj line) ((fromSource line).obj C)).σ 0 a := by
  rintro ⟨a,e⟩
  apply Coherent.Example.moving
  refine ⟨(atId line C).app _ a,read.symm.trans ?_⟩
  rw [e]
  exact congrFun ((atId line C).naturality (SimplexCategory.σ (0 : Fin 1)).op) a

theorem regression :
    IsColimitVertex diagram (Spaces.cocone line input) ∧
    diagram.app _ Coherent.firstThree = (toSpaces line).app _ (side 1) ∧
    coefficient 1 = 1 ∧
    ¬ ∃ a, path = (sHom ((fromSource line).obj line) ((fromSource line).obj C)).σ 0 a :=
  ⟨sequential line input (Compact.Example.line_good 0),first,coefficient_eq 1,moving⟩
end Example

end GLCFoundations.Spaces.Bridge
