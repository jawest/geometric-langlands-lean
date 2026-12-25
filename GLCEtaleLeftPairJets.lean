import GLCEtalePairMixedIdeal
import GLCFormallyEtalePowerTower
import GLCTripleJetsLocalFaces

open scoped TensorProduct
open GLCJet.SecondDiagonal
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 240000

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

def pairLeftMixedIdeal : Ideal (B ⊗[k] A) :=
  (KaehlerDifferential.ideal k B).comap (replaceSecond k A B B).toRingHom

theorem pair_left_augmentation_surj :
    Function.Surjective ((Ideal.Quotient.mk (KaehlerDifferential.ideal k B)).comp
      (replaceSecond k A B B).toRingHom) := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  let m : B ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.lmul' k
  refine ⟨m z ⊗ₜ[k] (1:A), ?_⟩
  change Ideal.Quotient.mk _ (replaceSecond k A B B (m z ⊗ₜ[k] (1:A))) =
    Ideal.Quotient.mk _ z
  rw [replaceSecond_tmul, map_one]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  change m (m z ⊗ₜ[k] 1 - z) = 0
  rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, mul_one, sub_self]

variable [Algebra.FormallyEtale A B]

def leftPairJetEquiv (n : ℕ) :
    letI := (replaceSecond k A B B).toAlgebra
    ((B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1)) ≃ₐ[B ⊗[k] A]
      ((B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B)^(n+1)) := by
  letI := (replaceSecond k A B B).toAlgebra
  letI : Algebra.FormallyEtale (B ⊗[k] A) (B ⊗[k] B) := replaceSecond_formallyEtale k A B B
  exact EtaleAugmentation.formallyEtaleFiniteAugmentationEquiv
    (KaehlerDifferential.ideal k B) (pair_left_augmentation_surj k A B) n

theorem leftPairJetEquiv_mk (n : ℕ) (x : B ⊗[k] A) :
    leftPairJetEquiv k A B n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (replaceSecond k A B B x) := rfl


omit [Algebra.FormallyEtale A B] in
theorem pairLeftMixedIdeal_eq_extended :
    pairLeftMixedIdeal k A B = mixedExtendedIdeal k A B := by
  rw [mixedExtendedIdeal_eq_kernel, mixedFold_replaceSecond]
  rfl

theorem leftPairJetEquiv_endpoints (n : ℕ) (a : A) (b : B) :
    leftPairJetEquiv k A B n (Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:A))) =
      Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:B)) ∧
    leftPairJetEquiv k A B n (Ideal.Quotient.mk _ ((1:B) ⊗ₜ[k] a)) =
      Ideal.Quotient.mk _ ((1:B) ⊗ₜ[k] (algebraMap A B a)) := by
  constructor <;> simp only [leftPairJetEquiv_mk, replaceSecond_tmul, map_one]

end
end GLCJet.EtaleTensor
