import GLCJetTowerUnique
import GLCJetTowerBuild

/-! Equality of first jets controls a supplied tower at every order.
The final equality is between the global endpoint isomorphisms. -/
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
open Overlap (pair)
variable (E H : System k R M) (d : ℕ)
local notation "L" => AlgHom.toRingHom (left k R d)
local notation "P" => AlgHom.toRingHom (right k R d)
local notation "J" => Jets k R d

include F in
theorem order_ext (h : E.iso 1 = H.iso 1) : E.iso d = H.iso d := by
  letI alg (i : s) : Algebra J (Jets k (A i) d) := (pair k R (A i) d).toAlgebra
  letI loc (i : s) : IsLocalization.Away (left k R d i.val) (Jets k (A i) d) := by
    letI := F.loc i
    exact local_pair k R d (A i) i.val
  let l := fun i : s => Glue.read L (left k (A i) d).toRingHom
    (Overlap.left k R (A i) d) (F.frame i)
  have hl (i : s) : IsLocalizedModule (.powers (left k R d i.val)) (l i) :=
    read_local L (left k (A i) d).toRingHom (Overlap.left k R (A i) d) (F.frame i) _
  apply LinearEquiv.ext
  intro z
  apply Law.detect F.spans L l hl
  intro i
  have evaluate_at (W : System k R M) :
      l i (W.iso d z) = (mat (F.frame i) (W.iso d)).mulVecLin
        (Glue.read P (right k (A i) d).toRingHom (Overlap.right k R (A i) d) (F.frame i) z) :=
    evaluate (p := P) (q := L) (a := (right k (A i) d).toRingHom)
      (b := (left k (A i) d).toRingHom)
      (Overlap.right k R (A i) d) (Overlap.left k R (A i) d) (F.frame i) (W.iso d) z
  rw [evaluate_at E,evaluate_at H,chart_ext (F.frame i) E H (F.chart i) h]

theorem extract_injective : Function.Injective (extract F) := by
  intro U V h
  have t := first_ext (U.iso 1) (V.iso 1) (U.normal 1) (V.normal 1)
    (congrArg FlatOp.op h)
  exact system_ext (order_ext F U V · t)

theorem build_extract : build F (extract F E) = E :=
  extract_injective F (extract_build F (extract F E))

theorem at_order : (build F (extract F E)).iso d = E.iso d := by
  rw [build_extract]

/-- Object equivalence on the fixed module. -/
def comparison : FlatOp k R M ≃ System k R M where
  toFun := build F
  invFun := extract F
  left_inv := extract_build F
  right_inv := build_extract F

end
end GLCJet.Tower
