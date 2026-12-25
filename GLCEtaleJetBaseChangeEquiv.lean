import GLCEtaleTensorQuotientChart
import GLCEtaleLeftJetFaces
import GLCEtaleTripleMixedIdeal

open scoped TensorProduct
open GLCJet.SecondDiagonal
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 640
set_option maxRecDepth 2600

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

local instance oldTripleAlgebra : Algebra A (Three k A) :=
  Algebra.TensorProduct.leftAlgebra (R := k) (S := A) (A := A) (B := (A ⊗[k] A))

local instance tripleBaseChangeAlgebra (n : ℕ) :
    Algebra B (B ⊗[A] (Three k A ⧸ (totalIdeal k A)^(n+1))) :=
  Algebra.TensorProduct.leftAlgebra (R := A) (S := B) (A := B)
    (B := (Three k A ⧸ (totalIdeal k A)^(n+1)))

def pairMixed_from_baseChange (n : ℕ) :
    B ⊗[A] ((A ⊗[k] A) ⧸ (KaehlerDifferential.ideal k A)^(n+1)) ≃ₐ[B]
      ((B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1)) :=
  (cancelTensorQuotient k A B A ((KaehlerDifferential.ideal k A)^(n+1))).trans
    (Ideal.quotientEquivAlgOfEq B (by
      rw [Ideal.map_pow,pairLeftMixedIdeal_eq_extended]
      rfl))

def tripleMixed_from_baseChange (n : ℕ) :
    B ⊗[A] (Three k A ⧸ (totalIdeal k A)^(n+1)) ≃ₐ[B]
      ((B ⊗[k] (A ⊗[k] A)) ⧸ (tripleLeftMixedIdeal k A B)^(n+1)) :=
  (cancelTensorQuotient k A B (A ⊗[k] A) ((totalIdeal k A)^(n+1))).trans
    (Ideal.quotientEquivAlgOfEq B (by
      rw [Ideal.map_pow,tripleLeftMixedIdeal_eq_extended]
      rfl))

theorem pairMixed_from_baseChange_mk (n : ℕ) (b : B) (a c : A) :
    pairMixed_from_baseChange k A B n
      (b ⊗ₜ[A] Ideal.Quotient.mk _ (a ⊗ₜ[k] c)) =
      Ideal.Quotient.mk _ (((algebraMap A B a) * b) ⊗ₜ[k] c) := by
  unfold pairMixed_from_baseChange
  rw [AlgEquiv.trans_apply,cancelTensorQuotient_tmul_mk,Ideal.quotientEquivAlgOfEq_mk]

theorem tripleMixed_from_baseChange_mk (n : ℕ) (b : B) (a c d : A) :
    tripleMixed_from_baseChange k A B n
      (b ⊗ₜ[A] Ideal.Quotient.mk _ (a ⊗ₜ[k] (c ⊗ₜ[k] d))) =
      Ideal.Quotient.mk _ (((algebraMap A B a) * b) ⊗ₜ[k] (c ⊗ₜ[k] d)) := by
  unfold tripleMixed_from_baseChange
  rw [AlgEquiv.trans_apply,cancelTensorQuotient_tmul_mk,Ideal.quotientEquivAlgOfEq_mk]

variable [Algebra.FormallyEtale A B]

/-- Left-endpoint base change of the actual finite two-point jets
along a formally étale chart map. -/
def pairJet_baseChange (n : ℕ) :
    B ⊗[A] ((A ⊗[k] A) ⧸ (KaehlerDifferential.ideal k A)^(n+1)) ≃ₐ[B]
      ((B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B)^(n+1)) := by
  refine { (pairMixed_from_baseChange k A B n).toRingEquiv.trans
    (leftPairJetRingEquiv k A B n) with commutes' := ?_ }
  intro b
  change leftPairJetRingEquiv k A B n (pairMixed_from_baseChange k A B n
    (b ⊗ₜ[A] Ideal.Quotient.mk _ ((1:A) ⊗ₜ[k] (1:A)))) =
      Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:B))
  rw [pairMixed_from_baseChange_mk,map_one,one_mul]
  change Ideal.Quotient.mk _ (replaceSecond k A B B (b ⊗ₜ[k] (1:A))) = _
  rw [replaceSecond_tmul,map_one]

/-- Left-endpoint base change of the actual total-order three-point
jets, replacing the middle and target chart factors. -/
def tripleJet_baseChange (n : ℕ) :
    B ⊗[A] (Three k A ⧸ (totalIdeal k A)^(n+1)) ≃ₐ[B]
      (Three k B ⧸ (totalIdeal k B)^(n+1)) := by
  refine { (tripleMixed_from_baseChange k A B n).toRingEquiv.trans
    (leftTripleJetRingEquiv k A B n) with commutes' := ?_ }
  intro b
  change leftTripleJetRingEquiv k A B n (tripleMixed_from_baseChange k A B n
    (b ⊗ₜ[A] Ideal.Quotient.mk _ ((1:A) ⊗ₜ[k] ((1:A) ⊗ₜ[k] (1:A))))) =
      Ideal.Quotient.mk _ (b ⊗ₜ[k] ((1:B) ⊗ₜ[k] (1:B)))
  rw [tripleMixed_from_baseChange_mk,map_one,one_mul]
  change Ideal.Quotient.mk _ (replaceAwayFromLeft k A B (b ⊗ₜ[k] ((1:A) ⊗ₜ[k] (1:A)))) = _
  rw [replaceAwayFromLeft_tmul,map_one]

theorem pairJet_baseChange_tmul_mk (n : ℕ) (b : B) (a c : A) :
    pairJet_baseChange k A B n (b ⊗ₜ[A] Ideal.Quotient.mk _ (a ⊗ₜ[k] c)) =
      Ideal.Quotient.mk _ (((algebraMap A B a) * b) ⊗ₜ[k] (algebraMap A B c)) := by
  change leftPairJetRingEquiv k A B n
    (pairMixed_from_baseChange k A B n (b ⊗ₜ[A] Ideal.Quotient.mk _ (a ⊗ₜ[k] c))) = _
  rw [pairMixed_from_baseChange_mk]
  change Ideal.Quotient.mk _
    (replaceSecond k A B B (((algebraMap A B a) * b) ⊗ₜ[k] c)) = _
  rw [replaceSecond_tmul]

theorem tripleJet_baseChange_tmul_mk (n : ℕ) (b : B) (a c d : A) :
    tripleJet_baseChange k A B n (b ⊗ₜ[A] Ideal.Quotient.mk _ (a ⊗ₜ[k] (c ⊗ₜ[k] d))) =
      Ideal.Quotient.mk _ (((algebraMap A B a) * b) ⊗ₜ[k]
        ((algebraMap A B c) ⊗ₜ[k] (algebraMap A B d))) := by
  change leftTripleJetRingEquiv k A B n
    (tripleMixed_from_baseChange k A B n
      (b ⊗ₜ[A] Ideal.Quotient.mk _ (a ⊗ₜ[k] (c ⊗ₜ[k] d)))) = _
  rw [tripleMixed_from_baseChange_mk]
  change Ideal.Quotient.mk _
    (replaceAwayFromLeft k A B (((algebraMap A B a) * b) ⊗ₜ[k] (c ⊗ₜ[k] d))) = _
  rw [replaceAwayFromLeft_tmul]

end
end GLCJet.EtaleTensor
