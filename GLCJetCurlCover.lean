import GLCJetCurlFlat
import GLCJetCurlDetect

/-! Apply the reverse test in each frame. Compatibility of the recovered
connections with the supplied global connection is a restriction equation,
independent of flatness. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Curl
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxSize 2500
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule

open GLCCurveFlat Overlap
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M : Type} [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)]
  {C : M →+ (Ω[R⁄k] ⊗[R] M)}
variable (F : Frames C m A) (hc : Leibniz k R M C)

omit [Fintype m] [DecidableEq m] in
theorem detect (hf : ∀ i, Flat (F.conn i) (F.rule i)) : Flat C hc := by
  intro x
  letI : ∀ i : s, IsLocalization (.powers i.val) (A i) := F.loc
  apply Module.eq_zero_of_isLocalized_span s F.spans
    (fun i => A i ⊗[R] ((⋀[R]^2 (Ω[R⁄k])) ⊗[R] M))
    (fun i => TensorProduct.mk R (A i) _ 1) (curvature C hc x)
  intro i
  apply local_zero k R (A i) (F.frame i) (.powers i.val)
  rw [← local_curvature k R (A i) (F.frame i) C (F.conn i) hc (F.rule i) (F.agrees i)]
  exact hf i _

local notation "L" i => AlgHom.toRingHom (LocalChart.left k (A i) 1)
local notation "P" i => AlgHom.toRingHom (LocalChart.right k (A i) 1)
local notation "V" i => (m → A i)
theorem on_cover
    (E : ∀ i, Pull (P i) (V i) ≃ₗ[Jets k (A i) 1] Pull (L i) (V i))
    (T : ∀ i, Matrix m m (Jets k (A i) 2))
    (he : ∀ i, F.conn i = Reverse.recover k (A i) (E i))
    (hcut : ∀ i, (GraphShear.cut k (A i) (show 1 ≤ 2 by decide)).mapMatrix (T i) = entries (E i))
    (hn : ∀ i, (aug k (A i) 2).toRingHom.mapMatrix (T i) = 1)
    (hco : ∀ i, GraphShear.cocycle k (A i) (T i)) : Flat C hc := by
  apply detect F hc
  intro i
  letI := (F.chart i).alg
  letI := (F.chart i).tower
  letI := (F.chart i).etale
  rw [ChartForms.flat_iff,he i,read_speed (E i) (T i) (hcut i),read_speed (E i) (T i) (hcut i)]
  exact vanishes _ _ _ (Rectangle.axis_commute k (A i)) (hn i) (hco i)

end
end GLCJet.Curl
