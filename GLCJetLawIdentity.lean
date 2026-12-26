import GLCJetLawCut

/-! Restricting along multiplication identifies both endpoint modules and
carries the descended isomorphism to the identity there. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Law
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000
open LocalChart ChartComparison Glue
attribute [local instance] Glue.pullModule
open Overlap (pair Frames coords)

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M : Type} [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
  {C : M →+ (Ω[R⁄k] ⊗[R] M)}
variable (F : Frames C m A) (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc)
  (edges : ∀ i j : s, Edge F i j) (d : ℕ)
local notation "J" => Jets k R d
local notation "L" => AlgHom.toRingHom (left k R d)
local notation "D₁" => AlgHom.toRingHom (right k R d)


theorem aug_square (k R A : Type) [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra R A] [IsScalarTower k R A] (d : ℕ) :
    (aug k A d).toRingHom.comp (pair k R A d) =
      (algebraMap R A).comp (aug k R d).toRingHom := by
  apply jet_hom_ext k R d
  · intro r
    change aug k A d (pair k R A d (left k R d r)) = algebraMap R A (aug k R d (left k R d r))
    rw [Overlap.left,aug_left,aug_left]
  · intro r
    change aug k A d (pair k R A d (right k R d r)) = algebraMap R A (aug k R d (right k R d r))
    rw [Overlap.right,aug_right,aug_right]

include hc fc in
theorem aug_matrix (i : s) :
    (aug k (A i) d).toRingHom.mapMatrix (matrix F d i) = 1 := by
  have e : (aug k (A i) 0).toRingHom.comp (GraphShear.cut k (A i) (Nat.zero_le d)) =
      (aug k (A i) d).toRingHom := by
    apply RingHom.ext
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  rw [← e]
  exact (congrArg (aug k (A i) 0).toRingHom.mapMatrix
    (chart_laws F hc fc d i).2).trans (map_one _)

theorem normalization :
    extend (aug k R d).toRingHom (p := D₁) (q := L)
      (p' := RingHom.id R) (q' := RingHom.id R)
      (aug_right k R d) (aug_left k R d) (transport F hc fc edges d) =
    LinearEquiv.refl R (Pull (RingHom.id R) M) := by
  let l (i : s) := Glue.read (RingHom.id R) (RingHom.id (A i)) (fun _ => rfl) (F.frame i)
  have hl (i : s) : IsLocalizedModule (.powers i.val) (l i) := by
    letI := F.loc i
    exact read_local (RingHom.id R) (RingHom.id (A i)) (fun _ => rfl) (F.frame i) _
  apply LinearEquiv.ext
  intro x
  apply detect F.spans (RingHom.id R) l hl
  intro i
  have h := read_global F hc fc edges d i (aug k R d).toRingHom
    (RingHom.id R) (RingHom.id R) (aug_right k R d) (aug_left k R d)
    (aug k (A i) d).toRingHom (RingHom.congr_fun (aug_square k R (A i) d))
    (RingHom.id (A i)) (RingHom.id (A i)) (fun _ => rfl) (fun _ => rfl)
    (aug_right k (A i) d) (aug_left k (A i) d) x
  rw [aug_matrix F hc fc d,Matrix.mulVecLin_apply,Matrix.one_mulVec] at h
  exact h

theorem diagonal_section (x : Pull D₁ M) :
    send (aug k R d).toRingHom (p := L) (p' := RingHom.id R) (aug_left k R d)
      (transport F hc fc edges d x) =
    send (aug k R d).toRingHom (p := D₁) (p' := RingHom.id R) (aug_right k R d) x := by
  have h := extend_send (aug k R d).toRingHom (p := D₁) (q := L)
    (p' := RingHom.id R) (q' := RingHom.id R) (aug_right k R d) (aug_left k R d)
    (transport F hc fc edges d) x
  rw [normalization F hc fc edges d] at h
  exact h.symm

end
end GLCJet.Law
