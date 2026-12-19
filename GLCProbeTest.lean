import GLCProbeEquality
import GLCProbeEnlarge
import GLCWideTest
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
open Wide.Rational
open Wide (loops send)
open Windows (Bounds part)
open SpaceBridge.Example (source good)
open FieldStages.Weights

namespace Rational

/-- Every candidate sequence misses a nonzero based class carried by
every comparison from a sufficiently large window colimit. -/
theorem survives (c : ℕ → Index) (start : Bounds Index) :
    ∃ v : loops source total, ¬ Based v 0 ∧
      (∀ n, ¬ ∃ y : loops source (Wide.stage (FiniteSupport.strictDiagram family) (c n)),
        Based (send source (Wide.inc x (c n)) y) v) ∧
      ∃ r₀ ≥ start, ∀ r ≥ r₀, Ready source x r {v} := by
  letI := FieldStages.filtered (Set ℕ)
  obtain ⟨_,v,_,h⟩ := omitted c
  refine ⟨v,?_,h,eventual (Direct.colimit family) good {v} start⟩
  intro hv
  apply h 0
  refine ⟨0,Wide.square.mpr ?_⟩
  rw [map_zero]
  exact (Wide.square.mp hv).symm

/-- The window probe keeps the two prescribed 2-simplices, including
their different tracks. Its indexing type has no countable cofinal sequence. -/
theorem changed (c : ℕ → Big) :
    (¬ ∀ a : Big, ∃ n, a ≤ c n) ∧
    ∃ (w : ConeData Wide.Rational.coherent 0) (b : Bounds Big),
      IsColimitVertex Wide.Rational.coherent w ∧
      Through FiberCone.Cospan.line Wide.Rational.coherent b ∧ Ready FiberCone.Cospan.line w b ∅ ∧
      ∃ z t : (part b : SSet) _⦋2⦌,
        (∀ i, Spaces.nerve.δ i (((part b).ι ≫ mapped).app _ z) =
          Spaces.nerve.δ i (((part b).ι ≫ mapped).app _ t)) ∧
        ((part b).ι ≫ mapped).app _ z ≠ ((part b).ι ≫ mapped).app _ t := by
  letI := FieldStages.filtered (Set ℕ)
  obtain ⟨no,same,diff,w,hw,_⟩ := tracks c
  obtain ⟨b,u⟩ := Windows.exhaust (op ⦋2⦌) (flag 1 0)
  obtain ⟨d,v⟩ := Windows.exhaust (op ⦋2⦌) (flag 0 1)
  obtain ⟨r,h,e⟩ := eventual hw (Telescope.Compact.Example.line_good 0) ∅ (b ⊔ d)
  exact ⟨no,w,r,hw,through _ _ _,e r le_rfl,⟨_,Windows.increasing (le_sup_left.trans h) _ u⟩,
    ⟨_,Windows.increasing (le_sup_right.trans h) _ v⟩,same,diff⟩

end Rational

end GLCFoundations.FilteredField.Probe
