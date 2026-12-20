import GLCJoinedColimit
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)

open scoped FieldStages.Weights
open SpaceBridge (coneOf Out comparisonEdge)
open SpaceBridge.Example (source good M onArrow toTotal)
open FieldStages.Weights.Telescope.Idem (Shape e)
open FilteredField.Test (P)
open Moore HomologicalComplex
namespace Check
attribute [local instance] FilteredField.Test.filtered

abbrev fromUnion := coneOf (SpaceBridge.collected source P)
abbrev intoTarget := coneOf (SpaceBridge.image source P)
abbrev paths := Out fromUnion intoTarget

/-- The comparison is a vertex of the full outgoing space. Here its
target admits a based edge with no based nullhomotopy square. -/
theorem actual_edge :
    (∃ j : paths _⦋0⦌, j.val = comparisonEdge source P ∧ j.val.tip = edge (SpaceBridge.forward source P)) ∧
    Reflection.contracts paths ∧
    ∃ x : basedEdges M, ¬ SpaceBridge.Based (onArrow (𝟙 _) x) (onArrow e x) ∧
      onArrow e (onArrow (𝟙 _) x) = onArrow e (onArrow e x) ∧
      ¬ SpaceBridge.Based (toTotal x) 0 := by
  obtain ⟨j,h⟩ := ApexFill.vertex (comparisonEdge source P)
    (SpaceBridge.start _ _ _ _) (SpaceBridge.finish _ _ _ _)
  obtain ⟨x,a,b,_,d⟩ := SpaceBridge.Example.regression.2.2.2
  refine ⟨⟨j,h,?_⟩,outgoing source P intoTarget,x,a,b,d⟩
  rw [h]
  exact SpaceBridge.apex _ _ _ _

theorem triangle (a : (∂Δ[2] : SSet.{1}) ⟶ paths) :
    ∃ g : Δ[2] ⟶ paths, (∂Δ[2]).ι ≫ g = a :=
  relative (ordinary source P) intoTarget _ a

theorem image_initial : IsColimitVertex _ (SpaceBridge.actual source P) :=
  canonical_perfect good

open LiftWindow.Signed
open SignedSpan.Rational (line)
/-- All signs and the failure of a natural reverse lift persist.
The universal property uses no splitting. -/
theorem large :
    (∀ c : ℕ → Index, ¬ ∀ x, ∃ n, Nonempty (x ⟶ c n)) ∧
    readSign v = 1 ∧ readSign (-v) = -1 ∧
    (∀ a : LiftWindow.graded thick ⟶ thick, ¬ QuasiIso
      (a.app LiftWindow.Signed.point)) ∧
    IsColimitVertex _ (applyCone (toSpaces line) (canonical thick)) := by
  have p := RightExact.Rational.signed
  exact ⟨noSequence,p.1,p.2.1,p.2.2.1,perfect (Windows.coherent_colimit thick)
    (boundedFiniteFieldCohomology line FieldStages.Mapping.Rational.finite_line)⟩

end Check
end GLCFoundations.Spaces.Resolution
