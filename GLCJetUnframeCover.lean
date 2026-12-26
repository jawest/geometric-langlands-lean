import GLCJetUnframeRecover

/-! The cover has no supplied connection or compatibility equations.
Its local connections and restriction proofs come from the first jet. -/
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

variable {k R M : Type} [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)]
  (fin : Finite s) (hs : Ideal.span s = ⊤)
  (loc : ∀ i, IsLocalization.Away i.val (A i))
  (charts : ∀ i, Chart k (A i)) (frames : ∀ i, A i ⊗[R] M ≃ₗ[A i] (m → A i))
  (E₁ : JetIso k R M 1) (E₂ : JetIso k R M 2)

theorem aug_cut (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    {n d : ℕ} (h : n ≤ d) :
    (aug k R n).toRingHom.comp (GraphShear.cut k R h) = (aug k R d).toRingHom := by
  apply RingHom.ext
  intro z
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

theorem aug_cut_matrix (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    {n d : ℕ} (h : n ≤ d) (T : Matrix m m (Jets k R d)) :
    (aug k R n).toRingHom.mapMatrix ((GraphShear.cut k R h).mapMatrix T) =
      (aug k R d).toRingHom.mapMatrix T := by
  apply Matrix.ext
  intro i j
  exact RingHom.congr_fun (aug_cut k R h) (T i j)

def recoveredFrames (h : Normalized E₁) :
    Overlap.Frames (Reverse.recover k R E₁) m A where
  finite := fin
  spans := hs
  loc := loc
  chart := charts
  frame := frames
  conn := fun i => Reverse.recover k (A i) (localIso (frames i) E₁)
  rule := fun i => Reverse.leibniz k (A i) _ (local_normalized (frames i) E₁ h)
  agrees := fun i => recover_restricts (frames i) E₁

include fin hs loc charts frames in
theorem converse (h : Normalized E₁)
    (ht : reduceJet E₂ (show 1 ≤ 2 by decide) = E₁) (hc : Cocycle E₂) :
    GLCCurveFlat.Flat (Reverse.recover k R E₁) (Reverse.leibniz k R E₁ h) := by
  refine Curl.on_cover (recoveredFrames fin hs loc charts frames E₁ h)
    (Reverse.leibniz k R E₁ h) (fun i => localIso (frames i) E₁)
    (fun i => mat (frames i) E₂) (fun _ => rfl)
    (fun i => first_cut (frames i) E₁ E₂ ht) ?_ (fun i => mat_cocycle (frames i) E₂ hc)
  intro i
  have t := mat_norm (frames i) E₁ h
  rw [← ht,← mat_cut,aug_cut_matrix] at t
  exact t

end
end GLCJet.Unframe
