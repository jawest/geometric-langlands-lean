import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 240000

variable (k A B C : Type u) [CommRing k] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [IsScalarTower k A B]

/-- Replace the first tensor factor, keeping the other factor fixed. -/
def replaceFirst : A ⊗[k] C →ₐ[A] B ⊗[k] C :=
  Algebra.TensorProduct.map (Algebra.ofId A B) (AlgHom.id k C)

theorem replaceFirst_tmul (a : A) (c : C) :
    replaceFirst k A B C (a ⊗ₜ[k] c) = (algebraMap A B a) ⊗ₜ[k] c := rfl

/-- The base change over the first tensor endpoint is the actual
tensor product formed by replacing that endpoint factor. -/
def replaceFirstBaseChange :
    letI := (replaceFirst k A B C).toAlgebra
    (A ⊗[k] C) ⊗[A] B ≃ₐ[A ⊗[k] C] B ⊗[k] C := by
  letI := (replaceFirst k A B C).toAlgebra
  let e := (Algebra.TensorProduct.comm A (A ⊗[k] C) B).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange k A B B C).toRingEquiv
  refine {e with commutes' := ?_}
  intro x
  change e (x ⊗ₜ[A] (1:B)) = replaceFirst k A B C x
  induction x using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul,map_zero,map_zero]
  | tmul a c =>
    change Algebra.TensorProduct.cancelBaseChange k A B B C
      (Algebra.TensorProduct.comm A (A ⊗[k] C) B ((a ⊗ₜ[k] c) ⊗ₜ[A] (1:B))) = _
    rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
      replaceFirst_tmul, Algebra.smul_def, mul_one]
  | add x y hx hy => rw [TensorProduct.add_tmul,map_add,map_add,hx,hy]

theorem replaceFirst_formallyEtale [Algebra.FormallyEtale A B] :
    letI := (replaceFirst k A B C).toAlgebra
    Algebra.FormallyEtale (A ⊗[k] C) (B ⊗[k] C) := by
  letI := (replaceFirst k A B C).toAlgebra
  exact Algebra.FormallyEtale.of_equiv (replaceFirstBaseChange k A B C)

end
end GLCJet.EtaleTensor
