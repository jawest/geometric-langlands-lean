import GLCEtaleTripleFactors
import GLCEtaleLeftPairJets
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

/-- Change both noninitial factors, in their given order. -/
def replaceAwayFromLeft : B ⊗[k] (A ⊗[k] A) →ₐ[k] Three k B :=
  (replaceLast k A B B B).comp (replaceMiddle k A B B A)

theorem replaceAwayFromLeft_tmul (b : B) (a c : A) :
    replaceAwayFromLeft k A B (b ⊗ₜ[k] (a ⊗ₜ[k] c)) =
      b ⊗ₜ[k] ((algebraMap A B a) ⊗ₜ[k] (algebraMap A B c)) := by
  unfold replaceAwayFromLeft
  rw [AlgHom.comp_apply, replaceMiddle_tmul, replaceLast_tmul]

def tripleLeftMixedIdeal : Ideal (B ⊗[k] (A ⊗[k] A)) :=
  (totalIdeal k B).comap (replaceAwayFromLeft k A B).toRingHom

theorem triple_left_augmentation_surj :
    Function.Surjective ((Ideal.Quotient.mk (totalIdeal k B)).comp
      (replaceAwayFromLeft k A B).toRingHom) := by
  intro q
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨collapse k B z ⊗ₜ[k] ((1:A) ⊗ₜ[k] (1:A)), ?_⟩
  change Ideal.Quotient.mk _ (replaceAwayFromLeft k A B _) = Ideal.Quotient.mk _ z
  rw [replaceAwayFromLeft_tmul, map_one]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  change collapse k B (point0 k B (collapse k B z) - z) = 0
  rw [map_sub,collapse_point0,sub_self]

variable [Algebra.FormallyEtale A B]

def leftTripleJetEquiv (n : ℕ) :
    letI := (replaceAwayFromLeft k A B).toAlgebra
    ((B ⊗[k] (A ⊗[k] A)) ⧸ (tripleLeftMixedIdeal k A B)^(n+1)) ≃ₐ[B ⊗[k] (A ⊗[k] A)]
      (Three k B ⧸ (totalIdeal k B)^(n+1)) := by
  letI := (replaceAwayFromLeft k A B).toAlgebra
  letI : Algebra.FormallyEtale (B ⊗[k] (A ⊗[k] A)) (Three k B) :=
    formallyEtale_comp_ringHom _ _ (replaceMiddle_formallyEtale k A B B A)
      (replaceLast_formallyEtale k A B B B)
  exact EtaleAugmentation.formallyEtaleFiniteAugmentationEquiv
    (totalIdeal k B) (triple_left_augmentation_surj k A B) n

theorem leftTripleJetEquiv_mk (n : ℕ) (x : B ⊗[k] (A ⊗[k] A)) :
    leftTripleJetEquiv k A B n (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (replaceAwayFromLeft k A B x) := rfl

end
end GLCJet.EtaleTensor
