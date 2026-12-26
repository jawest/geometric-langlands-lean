import GLCJetEtaleCurvature

/-! Both directions between free connections and pairs of matrix coefficients. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.ChartForms
open Rectangle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 1400
set_option synthInstance.maxHeartbeats 185000

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]
variable {m : Type} [Fintype m]
local notation "W" => Ω[B⁄k]
local notation "F" => m → B
local notation "dx" => frame k B 0
local notation "dy" => frame k B 1
variable (U V : Matrix m m B)

def cov (i : Fin 2) (A : Matrix m m B) : (m → B) →+ (m → B) where
  toFun z a := axis k B i (z a) + A.mulVecLin z a
  map_zero' := by funext a; simp
  map_add' z w := by funext a; simp only [map_add,Pi.add_apply,add_add_add_comm]

theorem cov_smul (i : Fin 2) (A : Matrix m m B) (b : B) (z : F) :
    cov k B i A (b • z) = b • cov k B i A z + axis k B i b • z := by
  funext a
  simp only [cov,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_smul,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,Derivation.leibniz]
  ring

def connection : (m → B) →+ (W ⊗[B] (m → B)) :=
  (TensorProduct.mk B W (m → B) dx).toAddMonoidHom.comp (cov k B 0 U) +
  (TensorProduct.mk B W (m → B) dy).toAddMonoidHom.comp (cov k B 1 V)

theorem connection_apply (z : F) :
    connection k B U V z = dx ⊗ₜ[B] cov k B 0 U z + dy ⊗ₜ[B] cov k B 1 V z := rfl

theorem rule : Leibniz k B F (connection k B U V) := by
  intro a z
  simp only [connection_apply,cov_smul,differential,tmul_add,add_tmul,smul_add,
    tmul_smul,← TensorProduct.smul_tmul']
  abel

variable [DecidableEq m]

theorem recover :
    coefficients k B (connection k B U V) 0 = U ∧
    coefficients k B (connection k B U V) 1 = V := by
  have H (i : Fin 2) (A : Matrix m m B) (a b : m) :
      cov k B i A (Pi.single b 1) a = A a b := by
    change axis k B i ((Pi.single b 1 : m → B) a) + A.mulVecLin (Pi.single b 1) a = _
    rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
    by_cases h : a = b <;> simp [Pi.single_apply,h]
  constructor <;> ext a b <;>
    simp [coefficients,dir,connection_apply,component_pure,read_frame,H]

theorem reconstruct (C : (m → B) →+ (W ⊗[B] (m → B))) (hc : Leibniz k B F C) :
    connection k B (coefficients k B C 0) (coefficients k B C 1) = C := by
  have H (i : Fin 2) (z : m → B) :
      cov k B i (coefficients k B C i) z = dir k B C i z := by
    funext a
    rw [dir_apply k B C hc]
    rfl
  apply AddMonoidHom.ext
  intro z
  rw [connection_apply,H,H]
  exact (components k B C z).symm

theorem flat_matrix :
    GLCCurveFlat.Flat (connection k B U V) (rule k B U V) ↔
      mixed (axis k B 0) (axis k B 1) U V = 0 := by
  rw [flat_iff,(recover k B U V).1,(recover k B U V).2]

end
end GLCJet.ChartForms
