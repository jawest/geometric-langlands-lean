import GLCSpencerDgConjugation
import GLCSpencerDgFrame
import GLCSpencerDgProjection

/-! Restrict actual operator entries and conjugate by the change of frame on the first generator. Naturality is proved on the lifted cochains. -/

namespace GLCSpencer.LocalDg
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 110000

open GLC1.ProjectiveLine MatCup TwoChart Cech
open GLCLaurent LaurentPolynomial
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "L" => LaurentPolynomial k
local notation "A" => GLCPolynomialWeyl.finiteOrder k
local notation "B" => GLCLaurent.finiteOrder k

variable [CharZero k]

def transport (i : Side.{u}) :=
  conjugateBy (dP k) (opRes k i) (dL k) (forward k i) (backward k i)

theorem natural (i : Side.{u}) (x : Local (P)) :
    transport k i (poly k x) = laurent k (pull k i x) := by
  have e := conjugate_lift (k := k) (R := A) (R' := B) (S := P) (S' := L)
    (mulP k) (dP k) (opRes k i) (dL k) (mulL k) (Forms.chartRing k i)
    (opRes_mul k i) (invJac k i) (jac k i) (jac_cancel k i) x
  unfold transport poly laurent pull forward backward block
  exact e

theorem natural_chain (i : Side.{u}) (x : Local (P)) :
    transport k i (boundary (dP k) (poly k x)) =
      boundary (dL k) (transport k i (poly k x)) := by
  rw [chainP,natural,natural,chainL,pull_d]

theorem natural_comp (i : Side.{u}) (x y : Local (P)) :
    transport k i (compose (dP k) (poly k x) (poly k y)) =
      compose (dL k) (transport k i (poly k x)) (transport k i (poly k y)) := by
  rw [natural,natural,composition,composition]
  exact (natural k i (cup x y)).trans (congrArg (laurent k) (pull_cup k i x y))

theorem overlap_star (i : Side.{u}) (x y : MatCup.Cochains k) :
    transport k i (poly k (chart k i (MatCup.star k x y))) =
      compose (dL k) (laurent k (pull k i (chart k i x))) (laurent k (pull k i (chart k i y))) := by
  rw [← chart_comp,natural_comp,natural,natural]

end
end GLCSpencer.LocalDg
