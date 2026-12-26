import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Localization.BaseChange

/-! Endpoint pullbacks and their actual localization in supplied chart frames. -/
open TensorProduct
namespace GLCJet.Glue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000

variable {R J A U : Type} [CommRing R] [CommRing J] [CommRing A] [CommRing U]
  {m : Type} [Fintype m] [DecidableEq m]

abbrev Pull (p : R →+* J) (M : Type) [AddCommGroup M] [Module R M] :=
  letI := p.toAlgebra
  J ⊗[R] M

variable {M : Type} [AddCommGroup M] [Module R M] (p : R →+* J)
  [Algebra R A] [Algebra J U] (a : A →+* U)
  (h : ∀ r, algebraMap J U (p r) = a (algebraMap R A r))
  (e : A ⊗[R] M ≃ₗ[A] (m → A))

def gen (x : M) : Pull p M :=
  letI := p.toAlgebra
  (1 : J) ⊗ₜ[R] x

theorem generate (P : Pull p M → Prop) (hz : P 0) (ha : ∀ x y, P x → P y → P (x+y))
    (hs : ∀ c : J, ∀ x, P x → P (c • x)) (hg : ∀ x : M, P (gen p x)) (z : Pull p M) : P z := by
  letI := p.toAlgebra
  induction z using TensorProduct.induction_on with
  | zero => exact hz
  | add x y hx hy => exact ha x y hx hy
  | tmul c x =>
    have hh := hs c _ (hg x)
    rwa [gen,smul_tmul',smul_eq_mul,mul_one] at hh

def baseFrame : U ⊗[J] Pull p M ≃ₗ[U] (m → U) := by
  letI := p.toAlgebra
  letI := a.toAlgebra
  letI := ((algebraMap J U).comp p).toAlgebra
  letI : IsScalarTower R J U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower R A U := IsScalarTower.of_algebraMap_eq h
  exact (AlgebraTensorModule.cancelBaseChange R J U U M).trans
    ((AlgebraTensorModule.cancelBaseChange R A U U M).symm.trans
      ((LinearEquiv.baseChange A U _ _ e).trans (piScalarRight A U U m)))

def read : Pull p M →ₗ[J] (m → U) :=
  ((baseFrame p a h e).restrictScalars J).toLinearMap.comp (TensorProduct.mk J U _ 1)

theorem read_gen (x : M) : read p a h e (gen p x) =
    fun i => a (e (1 ⊗ₜ[R] x) i) := by
  letI := p.toAlgebra
  letI := a.toAlgebra
  letI := ((algebraMap J U).comp p).toAlgebra
  letI : IsScalarTower R J U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower R A U := IsScalarTower.of_algebraMap_eq h
  change baseFrame p a h e ((1 : U) ⊗ₜ[J] ((1 : J) ⊗ₜ[R] x)) = _
  simp only [baseFrame,LinearEquiv.trans_apply,AlgebraTensorModule.cancelBaseChange_tmul,
    one_smul,AlgebraTensorModule.cancelBaseChange_symm_tmul,LinearEquiv.baseChange,AlgebraTensorModule.congr_tmul,map_one,
    LinearEquiv.refl_apply,piScalarRight_apply,piScalarRightHom_tmul,Algebra.smul_def,mul_one]
  rfl

theorem read_local (w : J) [IsLocalization (.powers w) U] :
    IsLocalizedModule (.powers w) (read p a h e) :=
  IsLocalizedModule.of_linearEquiv _ (TensorProduct.mk J U _ 1)
    ((baseFrame p a h e).restrictScalars J)

end
end GLCJet.Glue
