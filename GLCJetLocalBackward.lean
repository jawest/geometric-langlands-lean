import GLCJetLocalForward

open Algebra TensorProduct KaehlerDifferential
namespace GLCJet.LocalChart
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

def raw : Pair k A →ₐ[k] LeftLoc k A n s := (onSource k A n s).comp (q k A n)

def nilIdeal : Ideal (LeftLoc k A n s) := Ideal.map (raw k A n s).toRingHom (ideal k A)

theorem nilIdeal_power : nilIdeal k A n s ^ (n+1) = ⊥ := by
  rw [nilIdeal, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
  intro z hz
  change onSource k A n s (q k A n z) = 0
  have h : q k A n z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hz
  rw [h, map_zero]

theorem left_unit : IsUnit (onSource k A n s (left k A n s)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem right_unit : IsUnit (onSource k A n s (right k A n s)) :=
  GLCJet.LocalUnits.two_endpoint_units n k A (onSource k A n s).toRingHom s
    (left_unit k A n s)

def liftEndpoint (e : A →ₐ[k] LeftLoc k A n s) (h : IsUnit (e s)) :
    Base A s →ₐ[k] LeftLoc k A n s :=
  { IsLocalization.Away.lift s (show IsUnit (e.toRingHom s) from h) with
    commutes' := fun a => by
      change IsLocalization.Away.lift (S := Base A s) s (g := e.toRingHom)
        (show IsUnit (e.toRingHom s) from h) (algebraMap k (Base A s) a) = _
      rw [IsScalarTower.algebraMap_apply k A (Base A s), IsLocalization.Away.lift_eq]
      exact e.commutes a }

theorem liftEndpoint_base (e : A →ₐ[k] LeftLoc k A n s) (h : IsUnit (e s)) (a : A) :
    liftEndpoint k A n s e h (onBase k A s a) = e a :=
  IsLocalization.Away.lift_eq s (show IsUnit (e.toRingHom s) from h) a

def liftLeft : Base A s →ₐ[k] LeftLoc k A n s :=
  liftEndpoint k A n s ((onSource k A n s).comp (left k A n)) (left_unit k A n s)

def liftRight : Base A s →ₐ[k] LeftLoc k A n s :=
  liftEndpoint k A n s ((onSource k A n s).comp (right k A n)) (right_unit k A n s)

theorem liftLeft_base (a : A) :
    liftLeft k A n s (onBase k A s a) = onSource k A n s (left k A n a) :=
  liftEndpoint_base k A n s _ _ a

theorem liftRight_base (a : A) :
    liftRight k A n s (onBase k A s a) = onSource k A n s (right k A n a) :=
  liftEndpoint_base k A n s _ _ a

theorem same_mod_nilIdeal :
    (Ideal.Quotient.mk (nilIdeal k A n s)).comp (liftLeft k A n s).toRingHom =
      (Ideal.Quotient.mk (nilIdeal k A n s)).comp (liftRight k A n s).toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext a
  change Ideal.Quotient.mk _ (liftLeft k A n s (onBase k A s a)) =
    Ideal.Quotient.mk _ (liftRight k A n s (onBase k A s a))
  rw [liftLeft_base, liftRight_base, eq_comm]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have hm := Ideal.mem_map_of_mem (raw k A n s).toRingHom
    (KaehlerDifferential.one_smul_sub_smul_one_mem_ideal k a)
  change raw k A n s ((1 : A) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : A)) ∈ nilIdeal k A n s at hm
  rw [map_sub] at hm
  exact hm

def liftPair : Pair k (Base A s) →ₐ[k] LeftLoc k A n s :=
  Algebra.TensorProduct.lift (liftLeft k A n s) (liftRight k A n s) (fun _ _ => Commute.all _ _)

theorem liftPair_ideal :
    Ideal.map (liftPair k A n s).toRingHom (ideal k (Base A s)) ≤ nilIdeal k A n s := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [show ideal k (Base A s) = _ from
    (KaehlerDifferential.span_range_eq_ideal k (Base A s)).symm, Ideal.span_le]
  rintro _ ⟨a,rfl⟩
  change liftPair k A n s ((1 : Base A s) ⊗ₜ[k] a - a ⊗ₜ[k] (1 : Base A s)) ∈ nilIdeal k A n s
  rw [map_sub, liftPair, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
    map_one, map_one, one_mul, mul_one]
  have h := RingHom.congr_fun (same_mod_nilIdeal k A n s) a
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [map_sub]
  exact sub_eq_zero.mpr h.symm

theorem liftPair_kills (z : Pair k (Base A s)) (hz : z ∈ ideal k (Base A s) ^ (n+1)) :
    liftPair k A n s z = 0 := by
  have hmap : Ideal.map (liftPair k A n s).toRingHom (ideal k (Base A s) ^ (n+1)) ≤ ⊥ := by
    rw [Ideal.map_pow, ← nilIdeal_power k A n s]
    exact Ideal.pow_right_mono (liftPair_ideal k A n s) _
  exact Ideal.mem_bot.mp (hmap (Ideal.mem_map_of_mem (liftPair k A n s).toRingHom hz))

def backward : BaseJets k A n s →ₐ[k] LeftLoc k A n s :=
  Ideal.Quotient.liftₐ _ (liftPair k A n s) (liftPair_kills k A n s)

theorem backward_q (z : Pair k (Base A s)) :
    backward k A n s (q k (Base A s) n z) = liftPair k A n s z := rfl

theorem backward_left (a : Base A s) :
    backward k A n s (left k (Base A s) n a) = liftLeft k A n s a := by
  change backward k A n s (q k (Base A s) n (a ⊗ₜ[k] (1 : Base A s))) = _
  rw [backward_q, liftPair, Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem backward_right (a : Base A s) :
    backward k A n s (right k (Base A s) n a) = liftRight k A n s a := by
  change backward k A n s (q k (Base A s) n ((1 : Base A s) ⊗ₜ[k] a)) = _
  rw [backward_q, liftPair, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

end
end GLCJet.LocalChart
