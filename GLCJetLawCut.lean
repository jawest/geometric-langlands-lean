import GLCJetLawDetect

/-! The unique descended transport commutes with every order cut. -/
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


theorem read_global {W V : Type} [CommRing W] [CommRing V] [Algebra W V]
    (i : s) (f : J →+* W) (p q : R →+* W)
    (hp : ∀ r, f (D₁ r) = p r) (hq : ∀ r, f (L r) = q r)
    (g : Jets k (A i) d →+* V) (h : ∀ z, g (pair k R (A i) d z) = algebraMap W V (f z))
    (a b : A i →+* V)
    (ha : ∀ r, algebraMap W V (p r) = a (algebraMap R (A i) r))
    (hb : ∀ r, algebraMap W V (q r) = b (algebraMap R (A i) r))
    (sa : ∀ x, g (right k (A i) d x) = a x)
    (sb : ∀ x, g (left k (A i) d x) = b x) (x : Pull p M) :
    Glue.read q b hb (F.frame i)
      (extend f (p := D₁) (q := L) (p' := p) (q' := q) hp hq (transport F hc fc edges d) x) =
      (g.mapMatrix (matrix F d i)).mulVecLin (Glue.read p a ha (F.frame i) x) := by
  letI := (pair k R (A i) d).toAlgebra
  exact read_extend f (p := D₁) (q := L) (p' := p) (q' := q) hp hq g h
    (F.frame i) (a := (right k (A i) d).toRingHom) (b := (left k (A i) d).toRingHom)
    (a' := a) (b' := b) (Overlap.right k R (A i) d) (Overlap.left k R (A i) d)
    ha hb sa sb _ _ (restriction F hc fc edges d i) x

theorem truncate {r : ℕ} (h : r ≤ d) :
    extend (GraphShear.cut k R h) (p := D₁) (q := L)
      (p' := (right k R r).toRingHom) (q' := (left k R r).toRingHom)
      (fun _ => rfl) (fun _ => rfl) (transport F hc fc edges d) =
        transport F hc fc edges r := by
  letI alg (i : s) : Algebra (Jets k R r) (Jets k (A i) r) := (pair k R (A i) r).toAlgebra
  letI loc (i : s) : IsLocalization.Away (left k R r i.val) (Jets k (A i) r) := by
    letI := F.loc i
    exact local_pair k R r (A i) i.val
  have hl (i : s) : IsLocalizedModule (.powers (left k R r i.val)) (localLeft F r i) :=
    read_local (left k R r).toRingHom (left k (A i) r).toRingHom
      (Overlap.left k R (A i) r) (F.frame i) _
  apply LinearEquiv.ext
  intro x
  apply detect F.spans (left k R r).toRingHom (localLeft F r) hl
  intro i
  have a := read_global F hc fc edges d i (GraphShear.cut k R h)
    (right k R r).toRingHom (left k R r).toRingHom (fun _ => rfl) (fun _ => rfl)
    (GraphShear.cut k (A i) h) (RingHom.congr_fun (Overlap.cut k R (A i) h))
    (right k (A i) r).toRingHom (left k (A i) r).toRingHom
    (Overlap.right k R (A i) r) (Overlap.left k R (A i) r) (fun _ => rfl) (fun _ => rfl) x
  rw [chart_cut F d h] at a
  exact a.trans (restriction F hc fc edges r i x).symm

theorem truncate_section {r : ℕ} (h : r ≤ d) (x : Pull D₁ M) :
    send (GraphShear.cut k R h) (p := L) (p' := (left k R r).toRingHom) (fun _ => rfl)
      (transport F hc fc edges d x) =
    transport F hc fc edges r
      (send (GraphShear.cut k R h) (p := D₁) (p' := (right k R r).toRingHom) (fun _ => rfl) x) := by
  rw [← truncate F hc fc edges d h, extend_send]

end
end GLCJet.Law
