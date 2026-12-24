import GLCTripleJetsLocalBackward

open Algebra TensorProduct GLCJet.SecondDiagonal
namespace GLCJet.TripleChart
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048
variable (k : Type u) (A : Type v) [CommRing k] [CommRing A] [Algebra k A]
variable (n : ℕ) (s : A)

theorem q_tmul (a b c : A) :
    q k A n (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = x0 k A n a * (x1 k A n b * x2 k A n c) := by
  change q k A n (a ⊗ₜ[k] (b ⊗ₜ[k] c)) =
    q k A n (point0 k A a) * (q k A n (point1 k A b) * q k A n (point2 k A c))
  rw [← map_mul, ← map_mul, points_multiply]

theorem jet_ext {R : Type w} [CommRing R] {f g : Jets k A n →+* R}
    (h0 : ∀ a, f (x0 k A n a) = g (x0 k A n a))
    (h1 : ∀ a, f (x1 k A n a) = g (x1 k A n a))
    (h2 : ∀ a, f (x2 k A n a) = g (x2 k A n a)) : f = g := by
  apply RingHom.ext
  intro x
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (totalIdeal k A ^ (n+1)) x
  change f (q k A n z) = g (q k A n z)
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a bc =>
    induction bc using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp only [q_tmul, map_mul, h0, h1, h2]
    | add b c hb hc => simp only [tmul_add, map_add, hb, hc]
  | add a b ha hb => simp only [map_add, ha, hb]

theorem backward_forward :
    (backward k A n s).toRingHom.comp (forward k A n s) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (x0 k A n s))
  apply jet_ext k A n
  · intro a
    change backward k A n s (forward k A n s (source k A n s (x0 k A n a))) =
      source k A n s (x0 k A n a)
    rw [forward_source, toJets_0, backward_0, lift0_base]
  · intro a
    change backward k A n s (forward k A n s (source k A n s (x1 k A n a))) =
      source k A n s (x1 k A n a)
    rw [forward_source, toJets_1, backward_1, lift1_base]
  · intro a
    change backward k A n s (forward k A n s (source k A n s (x2 k A n a))) =
      source k A n s (x2 k A n a)
    rw [forward_source, toJets_2, backward_2, lift2_base]

theorem forward_liftE (e : A →ₐ[k] Loc k A n s) (he : IsUnit (e s))
    (q' : Base A s →ₐ[k] BaseJets k A n s)
    (h : ∀ a, forward k A n s (e a) = q' (base k A s a)) :
    (forward k A n s).comp (liftE k A n s e he).toRingHom = q'.toRingHom := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  ext a
  change forward k A n s (liftE k A n s e he (base k A s a)) = q' (base k A s a)
  rw [liftE_base, h]

theorem forward_0 :
    (forward k A n s).comp (lift0 k A n s).toRingHom = (x0 k (Base A s) n).toRingHom := by
  apply forward_liftE
  intro a
  change forward k A n s (source k A n s (x0 k A n a)) = _
  rw [forward_source, toJets_0]

theorem forward_1 :
    (forward k A n s).comp (lift1 k A n s).toRingHom = (x1 k (Base A s) n).toRingHom := by
  apply forward_liftE
  intro a
  change forward k A n s (source k A n s (x1 k A n a)) = _
  rw [forward_source, toJets_1]

theorem forward_2 :
    (forward k A n s).comp (lift2 k A n s).toRingHom = (x2 k (Base A s) n).toRingHom := by
  apply forward_liftE
  intro a
  change forward k A n s (source k A n s (x2 k A n a)) = _
  rw [forward_source, toJets_2]

theorem forward_backward :
    (forward k A n s).comp (backward k A n s).toRingHom = RingHom.id _ := by
  apply jet_ext k (Base A s) n
  · intro a
    change forward k A n s (backward k A n s (x0 k (Base A s) n a)) = x0 k (Base A s) n a
    rw [backward_0]
    exact RingHom.congr_fun (forward_0 k A n s) a
  · intro a
    change forward k A n s (backward k A n s (x1 k (Base A s) n a)) = x1 k (Base A s) n a
    rw [backward_1]
    exact RingHom.congr_fun (forward_1 k A n s) a
  · intro a
    change forward k A n s (backward k A n s (x2 k (Base A s) n a)) = x2 k (Base A s) n a
    rw [backward_2]
    exact RingHom.congr_fun (forward_2 k A n s) a

def localizationEquiv : Loc k A n s ≃+* BaseJets k A n s where
  __ := forward k A n s
  invFun := backward k A n s
  left_inv := RingHom.congr_fun (backward_forward k A n s)
  right_inv := RingHom.congr_fun (forward_backward k A n s)

theorem localizationEquiv_0 (a : Base A s) :
    localizationEquiv k A n s (lift0 k A n s a) = x0 k (Base A s) n a :=
  RingHom.congr_fun (forward_0 k A n s) a
theorem localizationEquiv_1 (a : Base A s) :
    localizationEquiv k A n s (lift1 k A n s a) = x1 k (Base A s) n a :=
  RingHom.congr_fun (forward_1 k A n s) a
theorem localizationEquiv_2 (a : Base A s) :
    localizationEquiv k A n s (lift2 k A n s a) = x2 k (Base A s) n a :=
  RingHom.congr_fun (forward_2 k A n s) a

end
end GLCJet.TripleChart
