import GLCTailChartTrack
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost
open LinearPost PathRect
open LinearPost.Signed (track track_injective)
open PathRect.Control (raw)

namespace Rational
/-- Read the track from the new transition on the constant section. -/
def decode (a : ℚ) : (hom (M FiberCone.Cospan.line FiberCone.Cospan.line)
    (M FiberCone.Cospan.line Square.Rational.C)) _⦋1⦌ := PathRect.pre (PathRect.back (long02 (raw a)) ≫ transition (raw a))
  (walk (short12 (raw a)))

theorem exact_track (a : ℚ) : decode a = track a := (readback (raw a)).2

theorem separates : decode 1 ≠ decode (-1) := by
  rw [exact_track,exact_track]
  exact fun e => (show (1 : ℚ) ≠ -1 by decide) (track_injective e)
end Rational

end GLCFoundations.TailChart
