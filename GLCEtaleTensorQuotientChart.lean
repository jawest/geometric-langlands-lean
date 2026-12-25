import GLCTensorQuotientBaseChange

open scoped TensorProduct
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

variable (k A B X : Type u) [CommRing k] [CommRing A] [CommRing B] [CommRing X]
variable [Algebra k A] [Algebra k B] [Algebra k X] [Algebra A B] [IsScalarTower k A B]

def changeLeftTensor : A ⊗[k] X →ₐ[k] B ⊗[k] X :=
  Algebra.TensorProduct.map ((Algebra.ofId A B).restrictScalars k) (AlgHom.id k X)

theorem cancel_transport_right :
    (Algebra.TensorProduct.cancelBaseChange k A B B X).toRingHom.comp
        (Algebra.TensorProduct.includeRight : (A ⊗[k] X) →ₐ[A] B ⊗[A] (A ⊗[k] X)).toRingHom =
      (changeLeftTensor k A B X).toRingHom := by
  ext z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change Algebra.TensorProduct.cancelBaseChange k A B B X ((1:B) ⊗ₜ[A] (a ⊗ₜ[k] x)) =
      changeLeftTensor k A B X (a ⊗ₜ[k] x)
    rw [Algebra.TensorProduct.cancelBaseChange_tmul,changeLeftTensor,Algebra.TensorProduct.map_tmul,
      Algebra.smul_def,mul_one]
    rfl
  | add x y hx hy => simpa only [map_add] using congrArg₂ (·+·) hx hy

theorem cancel_transport_ideal (I : Ideal (A ⊗[k] X)) :
    (GLCJet.TensorQuotient.extended A B (A ⊗[k] X) I).map
        (Algebra.TensorProduct.cancelBaseChange k A B B X).toRingHom =
      I.map (changeLeftTensor k A B X).toRingHom := by
  rw [GLCJet.TensorQuotient.extended, Ideal.map_map,cancel_transport_right]

/-- The base-changed quotient can be read in the actual changed tensor
ring by extending the ideal along the left factor. -/
def cancelTensorQuotient (I : Ideal (A ⊗[k] X)) :
    B ⊗[A] ((A ⊗[k] X) ⧸ I) ≃ₐ[B]
      ((B ⊗[k] X) ⧸ I.map (changeLeftTensor k A B X).toRingHom) :=
  (GLCJet.TensorQuotient.tensorQuotientEquiv A B (A ⊗[k] X) I).symm.trans
    (Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.cancelBaseChange k A B B X)
      (cancel_transport_ideal k A B X I).symm)

theorem cancelTensorQuotient_tmul_mk (I : Ideal (A ⊗[k] X)) (b : B) (a : A) (x : X) :
    cancelTensorQuotient k A B X I (b ⊗ₜ[A] Ideal.Quotient.mk I (a ⊗ₜ[k] x)) =
      Ideal.Quotient.mk _ (((algebraMap A B a) * b) ⊗ₜ[k] x) := by
  change Ideal.quotientEquivAlg _ _ (Algebra.TensorProduct.cancelBaseChange k A B B X)
      (cancel_transport_ideal k A B X I).symm
      (GLCJet.TensorQuotient.backward A B (A ⊗[k] X) I (b ⊗ₜ[A] Ideal.Quotient.mk I (a ⊗ₜ[k] x))) = _
  rw [GLCJet.TensorQuotient.backward_tmul_mk]
  change Ideal.Quotient.mk _
    (Algebra.TensorProduct.cancelBaseChange k A B B X (b ⊗ₜ[A] (a ⊗ₜ[k] x))) = _
  rw [Algebra.TensorProduct.cancelBaseChange_tmul,Algebra.smul_def]

end
end GLCJet.EtaleTensor
