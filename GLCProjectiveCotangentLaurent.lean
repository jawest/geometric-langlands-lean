import GLCProjectiveCotangentUniversal

/-! On the overlap the Kähler coefficient is read in the dlog X frame. Its two restrictions have exactly the weights of the actual matching sheaf. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCAffineCartier.Regular GLCAffineTildeHomUnique
namespace GLC1.ProjectiveLine.Cotangent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
variable (k : Type u) [Field k]
local notation "R" => Base k
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)

open KaehlerDifferential
open LaurentPolynomial (T)

private theorem tower : IsScalarTower R A B :=
  IsScalarTower.of_algebraMap_eq fun a => (toLaurentAlg.commutes a).symm

attribute [local instance] tower

private theorem etale : Algebra.FormallyEtale A B :=
  Algebra.FormallyEtale.of_isLocalization (Submonoid.powers (X : A))

attribute [local instance] etale

def dxFrame : Ω[B⁄R] ≃ₗ[B] B :=
  (tensorKaehlerEquivOfFormallyEtale R A B).symm.trans
    ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) (polynomialEquiv R)).trans
      (TensorProduct.AlgebraTensorModule.rid A B B))

theorem dxFrame_dx : dxFrame k (D R B (T 1)) = 1 := by
  rw [← toLaurent_X, ← LaurentPolynomial.algebraMap_eq_toLaurent, dxFrame,
    LinearEquiv.trans_apply, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.trans_apply, TensorProduct.AlgebraTensorModule.congr_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul, polynomialEquiv_D, derivative_X, one_smul]
  rfl

def logFrame : Ω[B⁄R] ≃ₗ[B] B :=
  (dxFrame k).trans (LinearEquiv.smulOfUnit (NilGauge.twist R 1))

theorem log_D (a : B) : logFrame k (D R B a) = NilGauge.relative R a := by
  let e := NilGauge.relative R
  have h := KUniversal.derivative_formula (RingHom.id B) e.toLinearMap.toAddMonoidHom
    (fun a b => (e.leibniz a b).trans (add_comm _ _))
    (fun c : R => e.map_algebraMap c) (dxFrame k) (T 1) (dxFrame_dx k) a
  change e a = dxFrame k (D R B a) * Weight.euler R (T 1) at h
  rw [Weight.euler_T,Int.cast_one,one_smul,mul_comm] at h
  exact h.symm

theorem dlog : logFrame k ((T (-1) : B) • D R B (T 1)) = 1 := by
  rw [map_smul,log_D]
  change T (-1) * Weight.euler R (T 1) = _
  rw [Weight.euler_T,Int.cast_one,one_smul, ← LaurentPolynomial.T_add,neg_add_cancel,
    LaurentPolynomial.T_zero]

theorem overlap (i : Side.{u}) (p : A) :
    logFrame k (D R B (Cubic.res R i p)) =
      (form (1 : Bˣ) i).val * Cubic.res R i (frame k i (D R A p)) := by
  have h := Cubic.formula k (show NilGauge.Compatible (1 : Bˣ) (0,0) from Cubic.trivial) i p
  rw [show potential ((0,0) : A × A) i = 0 by cases i <;> rfl,zero_mul,add_zero,
    show line (1 : Bˣ) i = 1 by cases i <;> rfl, Units.val_one,one_mul,
    show logCoeff ((0,0) : A × A) = 0 by
      unfold logCoeff
      rw [show ((0,0) : A × A) = 0 from rfl,map_zero,zero_mul],zero_mul,add_zero] at h
  rw [log_D, chart_D]
  exact h.symm

end
end GLC1.ProjectiveLine.Cotangent
