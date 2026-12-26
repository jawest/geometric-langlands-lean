import GLCJetEtaleRectangle
import GLCCurveExterior
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.FinCases

/-! Coordinates on relative 1-forms and the oriented second exterior power. -/
open TensorProduct KaehlerDifferential GLCCurveExterior
namespace GLCJet.ChartForms
open Rectangle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1400
set_option synthInstance.maxHeartbeats 185000

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
local notation "P" => MvPolynomial (Fin 2) k
local notation "W" => Ω[B⁄k]
local notation "T" => ⋀[B]^2 (Ω[B⁄k])
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]

def frame : Basis (Fin 2) B W :=
  ((mvPolynomialBasis k (Fin 2)).baseChange B).map
    (tensorKaehlerEquivOfFormallyEtale k P B)

theorem frame_eq (i : Fin 2) :
    frame k B i = D k B (coordinate k B i) := by
  rw [frame,Basis.map_apply,Basis.baseChange_apply,mvPolynomialBasis_apply,coordinate]
  exact ((tensorKaehlerEquivOfFormallyEtale k P B).symm_apply_eq.mp
    (tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k P B (MvPolynomial.X i))).symm

theorem read_frame (i j : Fin 2) :
    (axis k B i).liftKaehlerDifferential (frame k B j) = if j = i then 1 else 0 := by
  rw [frame_eq,Derivation.liftKaehlerDifferential_comp_D,axis_coordinate]

theorem expand (ω : W) :
    ω = (axis k B 0).liftKaehlerDifferential ω • frame k B 0 +
      (axis k B 1).liftKaehlerDifferential ω • frame k B 1 := by
  have h := (frame k B).sum_repr ω
  rw [Fin.sum_univ_two] at h
  conv_lhs => rw [← h]
  have H (i : Fin 2) : (axis k B i).liftKaehlerDifferential ω = (frame k B).repr ω i := by
    conv_lhs => rw [← h]
    fin_cases i <;> simp [read_frame]
  rw [H,H]

theorem differential (a : B) :
    D k B a = axis k B 0 a • frame k B 0 + axis k B 1 a • frame k B 1 := by
  simpa only [Derivation.liftKaehlerDifferential_comp_D] using expand k B (D k B a)

def volume : T := wedge B (frame k B 0) (frame k B 1)

def top : T →ₗ[B] B := exteriorPower.alternatingMapLinearEquiv (frame k B).det

theorem orientation : top k B (volume k B) = 1 := by
  change top k B (exteriorPower.ιMulti B 2 ![frame k B 0,frame k B 1]) = 1
  unfold top
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  have h : ![frame k B 0,frame k B 1] = ⇑(frame k B) := by
    funext i
    fin_cases i <;> rfl
  rw [h,Basis.det_self]

variable {M : Type} [AddCommGroup M] [Module B M]

def component (i : Fin 2) : (W ⊗[B] M) →ₗ[B] M :=
  (TensorProduct.lid B M).toLinearMap.comp ((axis k B i).liftKaehlerDifferential.rTensor M)

theorem component_pure (i : Fin 2) (ω : W) (z : M) :
    component k B i (ω ⊗ₜ[B] z) = (axis k B i).liftKaehlerDifferential ω • z := rfl

theorem split (t : W ⊗[B] M) :
    t = frame k B 0 ⊗ₜ[B] component k B 0 t + frame k B 1 ⊗ₜ[B] component k B 1 t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add,map_add,tmul_add,tmul_add,add_add_add_comm,← ha,← hb]
  | tmul ω z =>
    conv_lhs => rw [expand k B ω,add_tmul]
    simp only [component_pure,tmul_smul,← TensorProduct.smul_tmul']

def readVolume : (T ⊗[B] M) →ₗ[B] M :=
  (TensorProduct.lid B M).toLinearMap.comp ((top k B).rTensor M)

theorem readVolume_pure (z : M) : readVolume k B (volume k B ⊗ₜ[B] z) = z := by
  change top k B (volume k B) • z = z
  rw [orientation,one_smul]

end
end GLCJet.ChartForms
