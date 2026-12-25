import GLCEtaleTensorChange
import GLCFormallyEtalePowerTower
import Mathlib.RingTheory.Kaehler.Basic

open scoped TensorProduct
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 220000

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

/-- The mixed diagonal ideal before replacing the first endpoint. -/
def pairMixedIdeal : Ideal (A ⊗[k] B) :=
  (KaehlerDifferential.ideal k B).comap (replaceFirst k A B B).toRingHom

theorem pair_right_augmentation_surj :
    Function.Surjective ((Ideal.Quotient.mk (KaehlerDifferential.ideal k B)).comp
      (replaceFirst k A B B).toRingHom) := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  let m : B ⊗[k] B →ₐ[k] B := Algebra.TensorProduct.lmul' k
  refine ⟨(1 : A) ⊗ₜ[k] m z, ?_⟩
  change Ideal.Quotient.mk _ (replaceFirst k A B B (1 ⊗ₜ[k] m z)) =
    Ideal.Quotient.mk _ z
  rw [replaceFirst_tmul, map_one]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  change m (1 ⊗ₜ[k] m z - z) = 0
  rw [map_sub, Algebra.TensorProduct.lmul'_apply_tmul, one_mul, sub_self]

variable [Algebra.FormallyEtale A B]

/-- With the right endpoint kept fixed, changing just the first factor
along a formally étale map gives an isomorphism of actual finite jets. -/
def replaceFirstJetEquiv (n : ℕ) :
    letI := (replaceFirst k A B B).toAlgebra
    ((A ⊗[k] B) ⧸ (pairMixedIdeal k A B)^(n+1)) ≃ₐ[A ⊗[k] B]
      ((B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B)^(n+1)) := by
  letI := (replaceFirst k A B B).toAlgebra
  letI : Algebra.FormallyEtale (A ⊗[k] B) (B ⊗[k] B) :=
    replaceFirst_formallyEtale k A B B
  exact EtaleAugmentation.formallyEtaleFiniteAugmentationEquiv
    (KaehlerDifferential.ideal k B) (pair_right_augmentation_surj k A B) n

theorem replaceFirstJetEquiv_mk (n : ℕ) (x : A ⊗[k] B) :
    replaceFirstJetEquiv k A B n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (replaceFirst k A B B x) := rfl

theorem replaceFirstJetEquiv_endpoints (n : ℕ) (a : A) (b : B) :
    replaceFirstJetEquiv k A B n (Ideal.Quotient.mk _ (a ⊗ₜ[k] (1:B))) =
      Ideal.Quotient.mk _ ((algebraMap A B a) ⊗ₜ[k] (1:B)) ∧
    replaceFirstJetEquiv k A B n (Ideal.Quotient.mk _ ((1:A) ⊗ₜ[k] b)) =
      Ideal.Quotient.mk _ ((1:B) ⊗ₜ[k] b) := by
  constructor <;> simp only [replaceFirstJetEquiv_mk, replaceFirst_tmul, map_one]

end
end GLCJet.EtaleTensor
