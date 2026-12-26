import GLCJetAtlasChange

/-! A criterion for a proposed substitution to be the intrinsic chart
change. Only test constants, the target polynomial algebra and reduction. -/
open MvPolynomial TensorProduct
namespace GLCJet.Atlas
open MixedPairCoordinates
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1600
set_option maxRecDepth 2800

variable (k : Type u) [CommRing k] (σ τ B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]

theorem polynomial_endpoint (n : ℕ) (p : MvPolynomial σ k) :
    endpoint k σ B n (algebraMap (MvPolynomial σ k) B p) =
      Ideal.Quotient.mk _ (lawRight k σ B p) := by
  let w := upper k σ B p
  have h : EtaleTensor.leftPairJetRingEquiv k (MvPolynomial σ k) B n
      (Ideal.Quotient.mk _ w) =
      LocalChart.right k B n (algebraMap (MvPolynomial σ k) B p) := by
    change Ideal.Quotient.mk _ (EtaleTensor.replaceSecond k (MvPolynomial σ k) B B
      ((1 : B) ⊗ₜ[k] p)) = Ideal.Quotient.mk _
      ((1 : B) ⊗ₜ[k] algebraMap (MvPolynomial σ k) B p)
    rw [EtaleTensor.replaceSecond_tmul]
  change etalePairCoordinateEquiv k σ B n (LocalChart.right k B n _) = _
  rw [← h,etalePairCoordinateEquiv,RingEquiv.trans_apply,RingEquiv.symm_apply_apply,
    mixedTruncatedCoordinate_repr]
  exact congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_upper k σ B p)

variable [Algebra (MvPolynomial τ k) B] [IsScalarTower k (MvPolynomial τ k) B]
variable [Algebra.FormallyEtale (MvPolynomial τ k) B]

theorem recognize (n : ℕ) (g : Steps σ B n →+* Steps τ B n)
    (hc : ∀ b : B, g (Ideal.Quotient.mk _ (C b)) = Ideal.Quotient.mk _ (C b))
    (hp : ∀ p : MvPolynomial τ k,
      g (endpoint k σ B n (algebraMap (MvPolynomial τ k) B p)) =
        Ideal.Quotient.mk _ (lawRight k τ B p))
    (h0 : ∀ b, origin τ B n (g (endpoint k σ B n b)) = Ideal.Quotient.mk _ (C b)) :
    g = (changePair k σ τ B n).toRingHom := by
  have he (b : B) : g (endpoint k σ B n b) = changePair k σ τ B n (endpoint k σ B n b) :=
    (lift_change k σ τ B n (g.comp (endpoint k σ B n))
      (fun p => (hp p).trans (polynomial_endpoint k τ B n p).symm) h0 b).symm
  let π := Ideal.Quotient.mk (variablesIdeal σ B ^ (n+1))
  have h : g.comp π = (changePair k σ τ B n).toRingHom.comp π := by
    apply MvPolynomial.ringHom_ext
    · intro b
      exact (hc b).trans (change_left k σ τ B n b).symm
    · intro i
      have e := he (coord k σ B i)
      rw [endpoint_coord,map_add,map_add,map_add,hc,change_left] at e
      exact add_left_cancel e
  apply RingHom.ext
  intro z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  exact DFunLike.congr_fun h p

end
end GLCJet.Atlas
