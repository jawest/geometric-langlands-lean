import GLCEtaleTensorChange

open scoped TensorProduct
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

variable (k A B C : Type u) [CommRing k] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra k A] [Algebra k B] [Algebra k C] [Algebra A B] [IsScalarTower k A B]

def replaceSecond : C ⊗[k] A →ₐ[k] C ⊗[k] B :=
  Algebra.TensorProduct.map (AlgHom.id k C) ((Algebra.ofId A B).restrictScalars k)

theorem replaceSecond_tmul (c : C) (a : A) :
    replaceSecond k A B C (c ⊗ₜ[k] a) = c ⊗ₜ[k] (algebraMap A B a) := rfl

def swapRightLeft :
    letI : Algebra A (C ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
    C ⊗[k] A ≃ₐ[A] A ⊗[k] C := by
  letI : Algebra A (C ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
  refine {(Algebra.TensorProduct.comm k C A).toRingEquiv with commutes' := ?_}
  intro a
  exact Algebra.TensorProduct.comm_tmul k (1:C) a

def replaceSecondBaseChange :
    letI : Algebra A (C ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
    letI := (replaceSecond k A B C).toAlgebra
    (C ⊗[k] A) ⊗[A] B ≃ₐ[C ⊗[k] A] C ⊗[k] B := by
  letI : Algebra A (C ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
  letI := (replaceSecond k A B C).toAlgebra
  let e₁ := Algebra.TensorProduct.congr (swapRightLeft k A C) (AlgEquiv.refl : B ≃ₐ[A] B)
  letI := (replaceFirst k A B C).toAlgebra
  let e₂ := replaceFirstBaseChange k A B C
  let e₃ := Algebra.TensorProduct.comm k B C
  refine {e₁.toRingEquiv.trans (e₂.toRingEquiv.trans e₃.toRingEquiv) with commutes' := ?_}
  intro x
  change e₃ (e₂ (e₁ (x ⊗ₜ[A] (1:B)))) = replaceSecond k A B C x
  induction x using TensorProduct.induction_on with
  | zero => rw [TensorProduct.zero_tmul,map_zero,map_zero,map_zero,map_zero]
  | tmul c a =>
    have h₁ : e₁ ((c ⊗ₜ[k] a) ⊗ₜ[A] (1:B)) = (a ⊗ₜ[k] c) ⊗ₜ[A] (1:B) := by
      rfl
    rw [h₁]
    have h₂ := e₂.commutes (a ⊗ₜ[k] c)
    change e₂ ((a ⊗ₜ[k] c) ⊗ₜ[A] (1:B)) = replaceFirst k A B C (a ⊗ₜ[k] c) at h₂
    rw [h₂, replaceFirst_tmul, replaceSecond_tmul]
    exact Algebra.TensorProduct.comm_tmul k _ _
  | add x y hx hy =>
    rw [TensorProduct.add_tmul,map_add,map_add,map_add,map_add,hx,hy]

theorem replaceSecond_formallyEtale [Algebra.FormallyEtale A B] :
    letI := (replaceSecond k A B C).toAlgebra
    Algebra.FormallyEtale (C ⊗[k] A) (C ⊗[k] B) := by
  letI : Algebra A (C ⊗[k] A) := Algebra.TensorProduct.rightAlgebra
  letI := (replaceSecond k A B C).toAlgebra
  exact Algebra.FormallyEtale.of_equiv (replaceSecondBaseChange k A B C)

end
end GLCJet.EtaleTensor
