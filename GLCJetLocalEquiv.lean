import GLCJetLocalBackward

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.LocalChart
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

theorem q_tmul (a b : A) : q k A n (a ⊗ₜ[k] b) = left k A n a * right k A n b := by
  change q k A n (a ⊗ₜ[k] b) =
    q k A n (a ⊗ₜ[k] (1 : A)) * q k A n ((1 : A) ⊗ₜ[k] b)
  rw [← map_mul, TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem jet_hom_ext {R : Type w} [CommRing R] {f g : Jets k A n →+* R}
    (hl : ∀ a, f (left k A n a) = g (left k A n a))
    (hr : ∀ a, f (right k A n a) = g (right k A n a)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (ideal k A ^ (n+1)) x
  change f (q k A n z) = g (q k A n z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [q_tmul, map_mul, hl, hr]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem backward_forward :
    (backward k A n s).toRingHom.comp (forward k A n s) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (left k A n s))
  apply jet_hom_ext k A n
  · intro a
    change backward k A n s (forward k A n s (onSource k A n s (left k A n a))) =
      onSource k A n s (left k A n a)
    rw [forward_source, toBaseJets_left, backward_left, liftLeft_base]
  · intro a
    change backward k A n s (forward k A n s (onSource k A n s (right k A n a))) =
      onSource k A n s (right k A n a)
    rw [forward_source, toBaseJets_right, backward_right, liftRight_base]

theorem forward_leftLift :
    (forward k A n s).comp (liftLeft k A n s).toRingHom = (left k (Base A s) n).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext a
  change forward k A n s (liftLeft k A n s (onBase k A s a)) = left k (Base A s) n (onBase k A s a)
  rw [liftLeft_base, forward_source, toBaseJets_left]

theorem forward_rightLift :
    (forward k A n s).comp (liftRight k A n s).toRingHom = (right k (Base A s) n).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext a
  change forward k A n s (liftRight k A n s (onBase k A s a)) = right k (Base A s) n (onBase k A s a)
  rw [liftRight_base, forward_source, toBaseJets_right]

theorem forward_backward :
    (forward k A n s).comp (backward k A n s).toRingHom = RingHom.id _ := by
  apply jet_hom_ext k (Base A s) n
  · intro a
    change forward k A n s (backward k A n s (left k (Base A s) n a)) = left k (Base A s) n a
    rw [backward_left]
    exact RingHom.congr_fun (forward_leftLift k A n s) a
  · intro a
    change forward k A n s (backward k A n s (right k (Base A s) n a)) = right k (Base A s) n a
    rw [backward_right]
    exact RingHom.congr_fun (forward_rightLift k A n s) a

/-- Localizing at the first endpoint identifies actual finite jets with
the actual diagonal quotient over the principal open. -/
def localizationEquiv : LeftLoc k A n s ≃+* BaseJets k A n s where
  __ := forward k A n s
  invFun := backward k A n s
  left_inv := RingHom.congr_fun (backward_forward k A n s)
  right_inv := RingHom.congr_fun (forward_backward k A n s)

theorem localizationEquiv_left (a : A) :
    localizationEquiv k A n s (onSource k A n s (left k A n a)) =
     left k (Base A s) n (onBase k A s a) := by
  change forward k A n s (onSource k A n s (left k A n a)) = _
  rw [forward_source, toBaseJets_left]

theorem localizationEquiv_right (a : A) :
    localizationEquiv k A n s (onSource k A n s (right k A n a)) =
     right k (Base A s) n (onBase k A s a) := by
  change forward k A n s (onSource k A n s (right k A n a)) = _
  rw [forward_source, toBaseJets_right]

end
end GLCJet.LocalChart
