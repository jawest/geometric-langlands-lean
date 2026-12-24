import GLCJetLocalEquiv

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.LocalChart
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

def aug : Jets k A n →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (Algebra.TensorProduct.lmul' (S := A) k) <| by
    intro z hz
    exact Ideal.pow_le_self (Nat.succ_ne_zero _) hz

theorem aug_left (a : A) : aug k A n (left k A n a) = a := by
  change Algebra.TensorProduct.lmul' (S := A) k (a ⊗ₜ[k] (1 : A)) = a
  simp

theorem aug_right (a : A) : aug k A n (right k A n a) = a := by
  change Algebra.TensorProduct.lmul' (S := A) k ((1 : A) ⊗ₜ[k] a) = a
  simp

theorem aug_inverts :
    IsUnit (((onBase k A s).comp (aug k A n)) (left k A n s)) := by
  change IsUnit (onBase k A s (aug k A n (left k A n s)))
  rw [aug_left]
  exact IsLocalization.Away.algebraMap_isUnit s

def augLocalized : LeftLoc k A n s →+* Base A s :=
  IsLocalization.Away.lift (left k A n s) (aug_inverts k A n s)

theorem augLocalized_source (z : Jets k A n) :
    augLocalized k A n s (onSource k A n s z) = onBase k A s (aug k A n z) :=
  IsLocalization.Away.lift_eq (left k A n s) (aug_inverts k A n s) z

theorem localization_aug :
    (aug k (Base A s) n).toRingHom.comp (localizationEquiv k A n s).toRingHom =
      augLocalized k A n s := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (left k A n s))
  apply jet_hom_ext k A n
  · intro a
    change aug k (Base A s) n (localizationEquiv k A n s (onSource k A n s (left k A n a))) =
      augLocalized k A n s (onSource k A n s (left k A n a))
    rw [localizationEquiv_left, augLocalized_source, aug_left, aug_left]
  · intro a
    change aug k (Base A s) n (localizationEquiv k A n s (onSource k A n s (right k A n a))) =
      augLocalized k A n s (onSource k A n s (right k A n a))
    rw [localizationEquiv_right, augLocalized_source, aug_right, aug_right]

theorem localizationEquiv_liftLeft (a : Base A s) :
    localizationEquiv k A n s (liftLeft k A n s a) = left k (Base A s) n a :=
  RingHom.congr_fun (forward_leftLift k A n s) a

theorem localizationEquiv_liftRight (a : Base A s) :
    localizationEquiv k A n s (liftRight k A n s a) = right k (Base A s) n a :=
  RingHom.congr_fun (forward_rightLift k A n s) a

/-- The localization comparison also respects scalars from the base field
or ring; the two endpoint maps are specified separately. -/
def localizationAlgEquiv : LeftLoc k A n s ≃ₐ[k] BaseJets k A n s where
  __ := localizationEquiv k A n s
  commutes' := fun a => by
    rw [IsScalarTower.algebraMap_apply k (Jets k A n) (LeftLoc k A n s)]
    have h : algebraMap k (Jets k A n) a = left k A n (algebraMap k A a) := by
      rw [AlgHom.commutes]
    rw [h]
    change localizationEquiv k A n s (onSource k A n s (left k A n (algebraMap k A a))) = _
    rw [localizationEquiv_left, AlgHom.commutes, AlgHom.commutes]

end
end GLCJet.LocalChart
