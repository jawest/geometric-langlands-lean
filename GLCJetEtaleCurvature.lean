import GLCJetEtaleCoframe
import GLCCurveIntrinsicCurvature
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Read the actual curvature of a supplied connection in the oriented chart frame. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue GLCCurveExterior
namespace GLCJet.ChartForms
open Rectangle
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1400
set_option synthInstance.maxHeartbeats 185000

variable (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
variable [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B]
local notation "W" => Ω[B⁄k]
local notation "dx" => frame k B 0
local notation "dy" => frame k B 1

section
variable {M : Type} [AddCommGroup M] [Module B M]
variable (C : M →+ (Ω[B⁄k] ⊗[B] M))

def dir (i : Fin 2) : M →+ M := (component k B i).toAddMonoidHom.comp C

theorem dir_smul (hc : Leibniz k B M C) (i : Fin 2) (a : B) (z : M) :
    dir k B C i (a • z) = a • dir k B C i z + axis k B i a • z := by
  change component k B i (C (a • z)) = a • component k B i (C z) + _
  rw [hc,map_add,map_smul,component_pure,Derivation.liftKaehlerDifferential_comp_D]

theorem components (z : M) :
    C z = dx ⊗ₜ[B] dir k B C 0 z + dy ⊗ₜ[B] dir k B C 1 z :=
  split k B (C z)

omit [Algebra (MvPolynomial (Fin 2) k) B] [IsScalarTower k (MvPolynomial (Fin 2) k) B]
  [Algebra.FormallyEtale (MvPolynomial (Fin 2) k) B] in
theorem wedge_diag (ω : W) : wedge B ω ω = 0 :=
  (exteriorPower.ιMulti B 2).map_eq_zero_of_eq ![ω,ω] (i := 0) (j := 1) rfl (by decide)

theorem curvature_dirs (hc : Leibniz k B M C) (z : M) :
    GLCCurveFlat.curvature C hc z = volume k B ⊗ₜ[B]
      (dir k B C 0 (dir k B C 1 z) - dir k B C 1 (dir k B C 0 z)) := by
  have hswap : wedge B dy dx = -volume k B :=
    eq_neg_of_add_eq_zero_left (wedge_swap (R := B) dy dx)
  have exactForm (i : Fin 2) : dOne k B (frame k B i) = 0 := by rw [frame_eq,dOne_D]
  change GLCCurveFlat.nextD C hc (C z) = _
  rw [components k B C z,map_add,GLCCurveFlat.extend_tmul,GLCCurveFlat.extend_tmul,
    exactForm,exactForm,components k B C,components k B C,map_add,map_add]
  simp only [GLCCurveFlat.left_tmul,wedge_diag,hswap,neg_tmul,tmul_sub,zero_tmul]
  unfold volume
  abel

end

variable {m : Type} [DecidableEq m]
local notation "F" => m → B
variable (C : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B)))

def coefficients (i : Fin 2) : Matrix m m B :=
  Matrix.of fun a b => dir k B C i (Pi.single b 1) a

variable [Fintype m]

theorem dir_apply (hc : Leibniz k B F C) (i : Fin 2) (z : F) (a : m) :
    dir k B C i z a = axis k B i (z a) + ∑ b, coefficients k B C i a b * z b := by
  have hz : (∑ b, z b • (Pi.single b 1 : m → B)) = z := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← hz,map_sum,Finset.sum_apply]
  simp only [dir_smul k B C hc,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · simp [Pi.single_apply]
  · exact Finset.sum_congr rfl fun b _ => mul_comm _ _

theorem curvature_entry (hc : Leibniz k B F C) (a b : m) :
    readVolume k B (GLCCurveFlat.curvature C hc (Pi.single b 1)) a =
      mixed (axis k B 0) (axis k B 1) (coefficients k B C 0) (coefficients k B C 1) a b := by
  rw [curvature_dirs,readVolume_pure,Pi.sub_apply,dir_apply k B C hc 0,
    dir_apply k B C hc 1 (dir k B C 0 (Pi.single b 1))]
  simp only [mixed,Matrix.sub_apply,Matrix.add_apply,Matrix.map_apply,Matrix.mul_apply]
  rfl

theorem flat_iff (hc : Leibniz k B F C) :
    GLCCurveFlat.Flat C hc ↔
      mixed (axis k B 0) (axis k B 1) (coefficients k B C 0) (coefficients k B C 1) = 0 := by
  constructor
  · intro h
    apply Matrix.ext
    intro a b
    rw [← curvature_entry k B C hc,h,map_zero]
    rfl
  · intro h
    have z : GLCCurveFlat.curvature C hc = 0 := by
      apply (Pi.basisFun B m).ext
      intro b
      have H : readVolume k B (GLCCurveFlat.curvature C hc (Pi.single b 1)) = 0 := by
        funext a
        rw [curvature_entry k B C hc,h]
        rfl
      rw [curvature_dirs,readVolume_pure] at H
      rw [Pi.basisFun_apply,curvature_dirs,H,tmul_zero,LinearMap.zero_apply]
    intro v
    rw [z,LinearMap.zero_apply]

end
end GLCJet.ChartForms
