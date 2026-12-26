import GLCJetLawBase
import GLCJetLawThree

/-! Section detection on a spanning family and the uniquely descended maps. -/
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


theorem detect {R W X : Type} [CommRing R] [CommRing W] [AddCommGroup X] [Module W X]
    {s : Set R} (hs : Ideal.span s = ⊤) (u : R →+* W)
    {N : s → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module W (N i)]
    (l : ∀ i, X →ₗ[W] N i)
    (loc : ∀ i, IsLocalizedModule (.powers (u i.val)) (l i))
    (x y : X) (h : ∀ i, l i x = l i y) : x = y := by
  have ht : Ideal.span (u '' s) = ⊤ := by rw [← Ideal.map_span,hs,Ideal.map_top]
  let I : Ideal W := LinearMap.ker (LinearMap.toSpanSingleton W X (x-y))
  have hI : I = ⊤ := by
    by_contra hn
    obtain ⟨_,⟨a,ha,rfl⟩,hd⟩ := Ideal.exists_disjoint_powers_of_span_eq_top _ ht I hn
    let i : s := ⟨a,ha⟩
    letI := loc i
    obtain ⟨b,hb⟩ := (IsLocalizedModule.eq_iff_exists (.powers (u i.val)) (l i)).mp (h i)
    refine Set.disjoint_left.mp hd (show b.val ∈ (I : Set W) from ?_) b.property
    change b.val • (x - y) = 0
    rw [smul_sub]
    exact sub_eq_zero.mpr hb
  have a : (1:W) ∈ I := by rw [hI];trivial
  change (1:W) • (x-y) = 0 at a
  exact sub_eq_zero.mp (by simpa using a)

def transport : Pull D₁ M ≃ₗ[J] Pull L M :=
  (effective F d hc fc edges).choose

theorem restriction (i : s) (x : Pull D₁ M) :
    localLeft F d i (transport F hc fc edges d x) =
      (matrix F d i).mulVecLin (localRight F d i x) :=
  (effective F d hc fc edges).choose_spec.1 i x

include hc fc in
theorem chart_laws (i : s) :
    GraphShear.cocycle k (A i) (matrix F d i) ∧
      (GraphShear.cut k (A i) (Nat.zero_le d)).mapMatrix (matrix F d i) = 1 := by
  have h := ChartComparison.properties k (A i) (F.conn i) (F.rule i)
    (Overlap.restriction_flat k R (A i) (F.frame i) C (F.conn i) hc (F.rule i)
      (F.agrees i) fc) (F.chart i) d
  exact ⟨h.1,h.2.1⟩

theorem chart_cut {r : ℕ} (h : r ≤ d) (i : s) :
    (GraphShear.cut k (A i) h).mapMatrix (matrix F d i) = matrix F r i := by
  letI := (F.chart i).alg
  letI := (F.chart i).tower
  letI := (F.chart i).etale
  exact Triangle.cut k (A i) (ChartForms.coefficients k (A i) (F.conn i) 0)
    (ChartForms.coefficients k (A i) (F.conn i) 1) h

end
end GLCJet.Law
