import GLCFormallyEtaleQuotientPowers

namespace GLCJet.EtaleAugmentation
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

variable {R A S : Type u} [CommRing R] [CommRing A] [CommRing S]
variable [Algebra R A] [Algebra R S]

def quotientPowerTransition (I : Ideal A) {m n : ℕ} (h : m ≤ n) :
    (A ⧸ I^(n+1)) →ₐ[R] (A ⧸ I^(m+1)) :=
  Ideal.quotientMapₐ _ (AlgHom.id R A) (Ideal.pow_le_pow_right (Nat.succ_le_succ h))

theorem finiteForward_power_natural (J : Ideal S) {m n : ℕ} (h : m ≤ n) :
    (quotientPowerTransition (R := R) J h).comp (finiteForward (R := R) J n) =
      (finiteForward (R := R) J m).comp (quotientPowerTransition (baseIdeal (R := R) J) h) := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem finiteBackward_power_natural [Algebra.FormallyEtale R S] (J : Ideal S)
    (hsurj : Function.Surjective ((Ideal.Quotient.mk J).comp (algebraMap R S))) {m n : ℕ}
    (h : m ≤ n) :
    (quotientPowerTransition (R := R) (baseIdeal (R := R) J) h).comp (finiteBackward J hsurj n) =
      (finiteBackward J hsurj m).comp (quotientPowerTransition J h) := by
  ext x
  apply (formallyEtaleFiniteAugmentationEquiv J hsurj m).injective
  change finiteForward J m
    (quotientPowerTransition (R := R) (baseIdeal (R := R) J) h (finiteBackward J hsurj n x)) =
      finiteForward J m (finiteBackward J hsurj m (quotientPowerTransition J h x))
  have hf := DFunLike.congr_fun (finiteForward_power_natural (R := R) J h)
    (finiteBackward J hsurj n x)
  change quotientPowerTransition (R := R) J h (finiteForward J n (finiteBackward J hsurj n x)) =
    finiteForward J m (quotientPowerTransition (baseIdeal (R := R) J) h (finiteBackward J hsurj n x)) at hf
  rw [← hf]
  have inv₁ := DFunLike.congr_fun (finite_forward_backward J hsurj n) x
  have inv₂ := DFunLike.congr_fun (finite_forward_backward J hsurj m)
    (quotientPowerTransition (R := R) J h x)
  simpa only [AlgHom.comp_apply, AlgHom.id_apply] using
    (congrArg (quotientPowerTransition (R := R) J h) inv₁).trans inv₂.symm

end
end GLCJet.EtaleAugmentation
