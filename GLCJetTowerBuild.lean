import GLCJetTowerData
import GLCJetTowerEdges
import GLCJetTowerRestriction

/-! From a single global flat connection, build the required chart
operators and overlap identifications, then descend all orders. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Tower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open Unframe
variable {k R M : Type} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]
variable {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
variable (F : Cover k R M m s A)
variable (C : FlatOp k R M)

def charts : Overlap.Frames C.op m A where
  finite := F.finite
  spans := F.spans
  loc := F.loc
  chart := F.chart
  frame := F.frame
  conn := fun i => induced (F.frame i) C.op C.rule
  rule := fun i => induced_rule (F.frame i) C.op C.rule
  agrees := fun i => induced_restricts (F.frame i) C.op C.rule

def build : System k R M where
  iso := transport (charts F C) C.rule C.flat (edges (charts F C))
  normal := normalization (charts F C) C.rule C.flat (edges (charts F C))
  cut := fun {_n d} h => truncate (charts F C) C.rule C.flat (edges (charts F C)) d h
  law := Law.cocycle (charts F C) C.rule C.flat (edges (charts F C))

theorem extract_build : extract F (build F C) = C := by
  apply flat_ext
  exact Reverse.round_trip (charts F C) C.rule C.flat (edges (charts F C))

end
end GLCJet.Tower
