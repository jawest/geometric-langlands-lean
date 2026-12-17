import GLCSpacesComparison
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open CoherentNerve
open FieldStages.Weights FieldStages.Weights.Telescope
open SignedSpan.Rational (line)

namespace Rational
variable (j : ℕ)

abbrev source := (fromSource line).obj line
abbrev target := (fromSource line).obj (telescope Test.maps)

/-- The track in the image of a genuine full-ordinal triangle for
the sequence of rational multiplications by j + 2. -/
def moving : (sHom source target) _⦋1⦌ :=
  let h := Nat.le_succ j
  Right.move (congrArg (fromSource line).obj (Ordinal.src Test.maps h))
    (congrArg (fromSource line).obj (Ordinal.dst Test.maps h))
    (trianglePath ((toSpaces line).app _ (Ordinal.triangle Test.maps h)))

abbrev read := atId line (telescope Test.maps)

theorem recovers : read.app (op ⦋1⦌) (moving j) = actualTrack Test.maps j := by
  have e : moving j = (action line line (telescope Test.maps)).app (op ⦋1⦌)
      (Ordinal.path Test.maps (Nat.le_succ j)) :=
    move_image (fromSource line) (Ordinal.src Test.maps (Nat.le_succ j)) (Ordinal.dst Test.maps (Nat.le_succ j))
      (trianglePath (Ordinal.triangle Test.maps (Nat.le_succ j)))
  rw [e,Ordinal.path_adjacent]
  exact congrFun (NatTrans.congr_app (action_atId line (telescope Test.maps)) (op ⦋1⦌)) (actualTrack Test.maps j)

theorem regression :
    Test.coeff j (read.app (op ⦋1⦌) (moving j)) = -1 ∧
    ¬ ∃ x, (sHom source target).σ 0 x = moving j := by
  rw [recovers]
  refine ⟨Test.trace j,?_⟩
  rintro ⟨x,h⟩
  apply Test.moving j
  refine ⟨read.app _ x,?_⟩
  rw [← recovers,← h]
  exact (congrFun (read.naturality (SimplexCategory.σ (0 : Fin 1)).op) x).symm
end Rational

end GLCFoundations.Spaces
