import GLCEtaleLeftJets

open scoped TensorProduct
open GLCJet.SecondDiagonal GLCJet.TripleChart
namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 250000

variable (k A B : Type u) [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]

def mixedFace01 : B ⊗[k] A →ₐ[k] B ⊗[k] (A ⊗[k] A) :=
  Algebra.TensorProduct.map (AlgHom.id k B) Algebra.TensorProduct.includeLeft

def mixedFace02 : B ⊗[k] A →ₐ[k] B ⊗[k] (A ⊗[k] A) :=
  Algebra.TensorProduct.map (AlgHom.id k B) Algebra.TensorProduct.includeRight

theorem mixedFace01_compatible :
    (replaceAwayFromLeft k A B).comp (mixedFace01 k A B) =
      (edge k B 0 1).comp (replaceSecond k A B B) := by
  apply Algebra.TensorProduct.ext'
  intro b a
  change replaceAwayFromLeft k A B (b ⊗ₜ[k] (a ⊗ₜ[k] (1:A))) =
    twoMap k B (point0 k B) (point1 k B)
      (replaceSecond k A B B (b ⊗ₜ[k] a))
  rw [replaceAwayFromLeft_tmul, map_one, replaceSecond_tmul, twoMap_tmul]
  change _ = (b ⊗ₜ[k] ((1:B) ⊗ₜ[k] (1:B))) *
    (1 ⊗ₜ[k] ((algebraMap A B a) ⊗ₜ[k] (1:B)))
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem mixedFace02_compatible :
    (replaceAwayFromLeft k A B).comp (mixedFace02 k A B) =
      (edge k B 0 2).comp (replaceSecond k A B B) := by
  apply Algebra.TensorProduct.ext'
  intro b a
  change replaceAwayFromLeft k A B (b ⊗ₜ[k] ((1:A) ⊗ₜ[k] a)) =
    twoMap k B (point0 k B) (point2 k B)
      (replaceSecond k A B B (b ⊗ₜ[k] a))
  rw [replaceAwayFromLeft_tmul, map_one, replaceSecond_tmul, twoMap_tmul]
  change _ = (b ⊗ₜ[k] ((1:B) ⊗ₜ[k] (1:B))) *
    (1 ⊗ₜ[k] ((1:B) ⊗ₜ[k] (algebraMap A B a)))
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem mixedFace_ideal (f : B ⊗[k] A →ₐ[k] B ⊗[k] (A ⊗[k] A))
    (i j : Fin 3)
    (h : (replaceAwayFromLeft k A B).comp f = (edge k B i j).comp (replaceSecond k A B B)) :
    (pairLeftMixedIdeal k A B).map f.toRingHom ≤ tripleLeftMixedIdeal k A B := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro x hx
  change replaceAwayFromLeft k A B (f x) ∈ totalIdeal k B
  have e := DFunLike.congr_fun h x
  change replaceAwayFromLeft k A B (f x) = edge k B i j (replaceSecond k A B B x) at e
  rw [e]
  exact edge_ideal k B i j (Ideal.mem_map_of_mem (edge k B i j).toRingHom hx)

def mixedFaceJet (n : ℕ)
    (f : B ⊗[k] A →ₐ[k] B ⊗[k] (A ⊗[k] A))
    (hf : (pairLeftMixedIdeal k A B).map f.toRingHom ≤ tripleLeftMixedIdeal k A B) :
    ((B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1)) →ₐ[k]
      ((B ⊗[k] (A ⊗[k] A)) ⧸ (tripleLeftMixedIdeal k A B)^(n+1)) :=
  Ideal.quotientMapₐ _ f (Ideal.map_le_iff_le_comap.mp <| by
    rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf _)

variable [Algebra.FormallyEtale A B]

theorem mixedFaceJet_compatible (n : ℕ)
    (f : B ⊗[k] A →ₐ[k] B ⊗[k] (A ⊗[k] A)) (i j : Fin 3)
    (h : (replaceAwayFromLeft k A B).comp f = (edge k B i j).comp (replaceSecond k A B B))
    (v : (B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1)) :
    leftTripleJetEquiv k A B n (mixedFaceJet k A B n f (mixedFace_ideal k A B f i j h) v) =
      edgeJet k B n i j (leftPairJetEquiv k A B n v) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective v
  change Ideal.Quotient.mk _ (replaceAwayFromLeft k A B (f x)) =
    Ideal.Quotient.mk _ (edge k B i j (replaceSecond k A B B x))
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun h x)

def leftPairJetRingEquiv (n : ℕ) :
    ((B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1)) ≃+*
      ((B ⊗[k] B) ⧸ (KaehlerDifferential.ideal k B)^(n+1)) := by
  letI := (replaceSecond k A B B).toAlgebra
  exact (leftPairJetEquiv k A B n).toRingEquiv

def leftTripleJetRingEquiv (n : ℕ) :
    ((B ⊗[k] (A ⊗[k] A)) ⧸ (tripleLeftMixedIdeal k A B)^(n+1)) ≃+*
      (Three k B ⧸ (totalIdeal k B)^(n+1)) := by
  letI := (replaceAwayFromLeft k A B).toAlgebra
  exact (leftTripleJetEquiv k A B n).toRingEquiv

/-- The 1→2 face uses the lifted middle endpoint for scalars. The
definition uses the canonical quotient isomorphisms, not a second fixed
left endpoint on the mixed tensor ring. -/
def mixedFace12Jet (n : ℕ) :
    ((B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1)) →+*
      ((B ⊗[k] (A ⊗[k] A)) ⧸ (tripleLeftMixedIdeal k A B)^(n+1)) :=
  (leftTripleJetRingEquiv k A B n).symm.toRingHom.comp
    ((edgeJet k B n 1 2).toRingHom.comp (leftPairJetRingEquiv k A B n).toRingHom)

def mixedLeftEndpoint (n : ℕ) (b : B) :
    (B ⊗[k] A) ⧸ (pairLeftMixedIdeal k A B)^(n+1) :=
  Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:A))

def mixedLiftedMiddle (n : ℕ) (b : B) :
    (B ⊗[k] (A ⊗[k] A)) ⧸ (tripleLeftMixedIdeal k A B)^(n+1) :=
  (leftTripleJetRingEquiv k A B n).symm (Ideal.Quotient.mk _ (point1 k B b))

theorem mixedFace12_left_is_middle (n : ℕ) (b : B) :
    mixedFace12Jet k A B n (mixedLeftEndpoint k A B n b) = mixedLiftedMiddle k A B n b := by
  change (leftTripleJetRingEquiv k A B n).symm (edgeJet k B n 1 2
    (leftPairJetRingEquiv k A B n (Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:A))))) = _
  have h : leftPairJetRingEquiv k A B n (Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:A))) =
      GLCJet.LocalChart.left k B n b := by
    change Ideal.Quotient.mk _ (replaceSecond k A B B (b ⊗ₜ[k] (1:A))) =
      Ideal.Quotient.mk _ (b ⊗ₜ[k] (1:B))
    rw [replaceSecond_tmul,map_one]
  rw [h,edgeJet_left]
  rfl

end
end GLCJet.EtaleTensor
