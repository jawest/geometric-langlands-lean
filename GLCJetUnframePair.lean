import GLCJetUnframeScalar

/-! Arbitrary unframed endpoint pullback isomorphisms, their restrictions
and their normalization and truncation in the chart basis. -/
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

open Overlap (pair)
variable {k R A M : Type} [CommRing k] [CommRing R] [CommRing A] [Algebra k R]
  [Algebra k A] [Algebra R A] [IsScalarTower k R A] [AddCommGroup M] [Module R M]
  {m : Type} [Fintype m] [DecidableEq m]
  (e : A ⊗[R] M ≃ₗ[A] (m → A))
  {d : ℕ}
open Overlap (triple)


abbrev JetIso (k R M : Type) [CommRing k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] (n : ℕ) :=
  Pull (right k R n).toRingHom M ≃ₗ[Jets k R n] Pull (left k R n).toRingHom M



variable (E : JetIso k R M d)
local notation "PR" => AlgHom.toRingHom (right k R d)
local notation "q₀" => AlgHom.toRingHom (left k R d)
local notation "PA" => AlgHom.toRingHom (right k A d)
local notation "LA" => AlgHom.toRingHom (left k A d)

def localIso : JetIso k A (m → A) d :=
  letI := (pair k R A d).toAlgebra
  restrictIso (p := PR) (q := q₀) (a := PA) (b := LA)
    (Overlap.right k R A d) (Overlap.left k R A d) e E

def mat : Matrix m m (Jets k A d) :=
  letI := (pair k R A d).toAlgebra
  record (p := PR) (q := q₀) (a := PA) (b := LA)
    (Overlap.right k R A d) (Overlap.left k R A d) e E

theorem mat_entry (i j : m) :
    Curl.column LA m (localIso e E (gen PA (Pi.single j 1))) i = mat e E i j := by
  letI := (pair k R A d).toAlgebra
  exact record_entry (p := PR) (q := q₀) (a := PA) (b := LA)
    (Overlap.right k R A d) (Overlap.left k R A d) e E i j

def reduceJet {n : ℕ} (h : n ≤ d) : JetIso k R M n :=
  extend (GraphShear.cut k R h) (p := PR) (q := q₀)
    (p' := (right k R n).toRingHom) (q' := (left k R n).toRingHom)
    (fun _ => rfl) (fun _ => rfl) E

def Normalized : Prop :=
  extend (aug k R d).toRingHom (p := PR) (q := q₀) (p' := RingHom.id R)
    (q' := RingHom.id R) (aug_right k R d) (aug_left k R d) E =
      LinearEquiv.refl R (Pull (RingHom.id R) M)

theorem mat_cut {n : ℕ} (h : n ≤ d) :
    (GraphShear.cut k A h).mapMatrix (mat e E) = mat e (reduceJet E h) := by
  letI := (pair k R A d).toAlgebra
  letI := (pair k R A n).toAlgebra
  exact (record_extend (p := PR) (q := q₀) (a := PA) (b := LA)
    (p' := (right k R n).toRingHom) (q' := (left k R n).toRingHom)
    (a' := (right k A n).toRingHom) (b' := (left k A n).toRingHom)
    (Overlap.right k R A d) (Overlap.left k R A d) e E
    (GraphShear.cut k R h) (fun _ => rfl) (fun _ => rfl)
    (GraphShear.cut k A h) (RingHom.congr_fun (Overlap.cut k R A h))
    (Overlap.right k R A n) (Overlap.left k R A n) (fun _ => rfl) (fun _ => rfl)).symm

theorem mat_norm (h : Normalized E) : (aug k A d).toRingHom.mapMatrix (mat e E) = 1 := by
  letI := (pair k R A d).toAlgebra
  have t := record_extend (p := PR) (q := q₀) (a := PA) (b := LA)
    (p' := RingHom.id R) (q' := RingHom.id R) (a' := RingHom.id A) (b' := RingHom.id A)
    (Overlap.right k R A d) (Overlap.left k R A d) e E
    (aug k R d).toRingHom (aug_right k R d) (aug_left k R d)
    (aug k A d).toRingHom (RingHom.congr_fun (aug_square k R A d))
    (fun _ => rfl) (fun _ => rfl) (aug_right k A d) (aug_left k A d)
  unfold Normalized at h
  rw [h,record_refl] at t
  exact t.symm

theorem first_cut (E₁ : JetIso k R M 1) (E₂ : JetIso k R M 2)
    (h : reduceJet E₂ (show 1 ≤ 2 by decide) = E₁) :
    (GraphShear.cut k A (show 1 ≤ 2 by decide)).mapMatrix (mat e E₂) =
      Curl.entries (localIso e E₁) := by
  rw [mat_cut,h]
  exact Matrix.ext fun i j => (mat_entry e E₁ i j).symm

end
end GLCJet.Unframe
