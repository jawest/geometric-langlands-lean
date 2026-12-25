import GLCEtaleTensorSecond
import GLCEtaleRingMapComp

open scoped TensorProduct
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 90000

variable (k A B C D : Type u) [CommRing k] [CommRing A] [CommRing B] [CommRing C] [CommRing D]
variable [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
variable [Algebra A B] [IsScalarTower k A B]

/-- Replace the last of three ordered tensor factors. -/
def replaceLast : C ⊗[k] (D ⊗[k] A) →ₐ[k] C ⊗[k] (D ⊗[k] B) :=
  (Algebra.TensorProduct.assoc k C D B).toAlgHom.comp
    ((replaceSecond k A B (C ⊗[k] D)).comp (Algebra.TensorProduct.assoc k C D A).symm.toAlgHom)

theorem replaceLast_tmul (c : C) (d : D) (a : A) :
    replaceLast k A B C D (c ⊗ₜ[k] (d ⊗ₜ[k] a)) = c ⊗ₜ[k] (d ⊗ₜ[k] (algebraMap A B a)) := by
  change Algebra.TensorProduct.assoc k C D B
    (replaceSecond k A B (C ⊗[k] D) ((Algebra.TensorProduct.assoc k C D A).symm
      (c ⊗ₜ[k] (d ⊗ₜ[k] a)))) = _
  rw [Algebra.TensorProduct.assoc_symm_tmul, replaceSecond_tmul, Algebra.TensorProduct.assoc_tmul]

theorem replaceLast_formallyEtale [Algebra.FormallyEtale A B] :
    (replaceLast k A B C D).toRingHom.FormallyEtale :=
  formallyEtale_comp_ringHom _ _ (formallyEtale_comp_ringHom _ _
    (formallyEtale_ringEquiv (Algebra.TensorProduct.assoc k C D A).symm.toRingEquiv)
    (replaceSecond_formallyEtale k A B (C ⊗[k] D)))
    (formallyEtale_ringEquiv (Algebra.TensorProduct.assoc k C D B).toRingEquiv)

/-- Replace the middle tensor factor without changing endpoint labels. -/
def replaceMiddle : C ⊗[k] (A ⊗[k] D) →ₐ[k] C ⊗[k] (B ⊗[k] D) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[k] C) (Algebra.TensorProduct.comm k D B)).toAlgHom.comp
    ((replaceLast k A B C D).comp
      (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[k] C) (Algebra.TensorProduct.comm k A D)).toAlgHom)

theorem replaceMiddle_tmul (c : C) (a : A) (d : D) :
    replaceMiddle k A B C D (c ⊗ₜ[k] (a ⊗ₜ[k] d)) = c ⊗ₜ[k] ((algebraMap A B a) ⊗ₜ[k] d) := by
  change (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[k] C)
    (Algebra.TensorProduct.comm k D B))
    (replaceLast k A B C D (c ⊗ₜ[k] (d ⊗ₜ[k] a))) = _
  rw [replaceLast_tmul]
  rfl

theorem replaceMiddle_formallyEtale [Algebra.FormallyEtale A B] :
    (replaceMiddle k A B C D).toRingHom.FormallyEtale :=
  formallyEtale_comp_ringHom _ _ (formallyEtale_comp_ringHom _ _
    (formallyEtale_ringEquiv
      (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[k] C) (Algebra.TensorProduct.comm k A D)).toRingEquiv)
    (replaceLast_formallyEtale k A B C D))
    (formallyEtale_ringEquiv
      (Algebra.TensorProduct.congr (AlgEquiv.refl : C ≃ₐ[k] C) (Algebra.TensorProduct.comm k D B)).toRingEquiv)

end
end GLCJet.EtaleTensor
