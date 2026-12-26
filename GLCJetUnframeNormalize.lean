import GLCJetUnframeCover

/-! An order-two isomorphism suffices. Its first-order truncation
inherits the diagonal normalization. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Unframe
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 910000
set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 220000
open LocalChart ChartComparison Glue Law
attribute [local instance] Glue.pullModule


section
variable {R B U W M : Type} [CommRing R] [CommRing B] [CommRing U] [CommRing W]
  [AddCommGroup M] [Module R M] (f : B →+* U) (g : U →+* W) (l : B →+* W)
  {p : R →+* B} {a : R →+* U} {u : R →+* W}
  (hf : ∀ x, f (p x) = a x) (hg : ∀ x, g (a x) = u x) (hl : ∀ x, l (p x) = u x)

theorem send_comp (eq : g.comp f = l) (z : Pull p M) :
    send g hg (send f hf z) = send l hl z := by
  induction z using Reverse.pull_induct p with
  | hz => simp [send]
  | ha x y hx hy =>
    simp only [send,tmul_add,map_add] at hx hy ⊢
    rw [hx,hy]
  | hg c x =>
    rw [Reverse.send_scalar,Reverse.send_scalar,Reverse.send_scalar,send_gen,send_gen,send_gen,
      ← RingHom.comp_apply,eq]
end

variable {k R M : Type} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M]

theorem reduce_normalized {n d : ℕ} (E : JetIso k R M d) (h : Normalized E) (hn : n ≤ d) :
    Normalized (reduceJet E hn) := by
  unfold Normalized
  unfold Normalized at h
  apply LinearEquiv.ext
  intro z
  induction z using generate (RingHom.id R) with
  | hz => simp
  | ha x y hx hy => rw [map_add,map_add,hx,hy]
  | hs c x hx => rw [map_smul,map_smul,hx]
  | hg x =>
    let f := GraphShear.cut k R hn
    have u := send_comp f (aug k R n).toRingHom (aug k R d).toRingHom
      (p := (left k R d).toRingHom) (a := (left k R n).toRingHom) (u := RingHom.id R)
      (fun _ => rfl) (aug_left k R n) (aug_left k R d) (aug_cut k R hn)
      (E (gen (right k R d).toRingHom x))
    have v := extend_send (aug k R d).toRingHom
      (p := (right k R d).toRingHom) (q := (left k R d).toRingHom)
      (p' := RingHom.id R) (q' := RingHom.id R)
      (aug_right k R d) (aug_left k R d) E (gen (right k R d).toRingHom x)
    rw [h,LinearEquiv.refl_apply,send_gen] at v
    rw [LinearEquiv.refl_apply]
    conv_lhs => rw [← send_gen (aug k R n).toRingHom (p := (right k R n).toRingHom)
      (p' := RingHom.id R) (aug_right k R n),extend_send,reduceJet,
      ← send_gen f (p := (right k R d).toRingHom) (p' := (right k R n).toRingHom)
        (fun _ => rfl),extend_send]
    exact u.trans v.symm

variable {m : Type} [Fintype m] [DecidableEq m] {s : Set R} {A : s → Type}
  [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] [∀ i, Algebra R (A i)]
  [∀ i, IsScalarTower k R (A i)]

theorem order_two (fin : Finite s) (hs : Ideal.span s = ⊤)
    (loc : ∀ i, IsLocalization.Away i.val (A i))
    (charts : ∀ i, Chart k (A i)) (frames : ∀ i, A i ⊗[R] M ≃ₗ[A i] (m → A i))
    (E : JetIso k R M 2) (h : Normalized E) (hc : Cocycle E) :
    GLCCurveFlat.Flat (Reverse.recover k R (reduceJet E (show 1 ≤ 2 by decide)))
      (Reverse.leibniz k R _ (reduce_normalized E h (show 1 ≤ 2 by decide))) :=
  converse fin hs loc charts frames _ E (reduce_normalized E h _) rfl hc

end
end GLCJet.Unframe
