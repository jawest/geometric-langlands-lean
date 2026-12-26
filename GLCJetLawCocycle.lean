import GLCJetLawCut

/-! The global ordered cocycle on the total three-point jet quotient. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Law
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 5100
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

local notation "K" => TripleChart.Jets k R d

theorem face_left (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (d : ℕ) (i j : Fin 3) (x : R) :
    GraphShear.face k R i j (left k R d x) = pt k R d i x :=
  TripleChart.edgeJet_left k R d i j x

theorem face_right (k R : Type) [CommRing k] [CommRing R] [Algebra k R]
    (d : ℕ) (i j : Fin 3) (x : R) :
    GraphShear.face k R i j (right k R d x) = pt k R d j x :=
  TripleChart.edgeJet_right k R d i j x

/-- The j-to-i map is base extension of E along the ordered face ij. -/
def edge (i j : Fin 3) : Pull (pt k R d j) M ≃ₗ[K] Pull (pt k R d i) M :=
  extend (GraphShear.face k R i j) (p := D₁) (q := L)
    (p' := pt k R d j) (q' := pt k R d i)
    (face_right k R d i j) (face_left k R d i j) (transport F hc fc edges d)

abbrev columns (B V m : Type) [CommRing B] [CommRing V] [Algebra B V] : Module B (m → V) := inferInstance

def tripleRead (i : Fin 3) (a : s) :
    letI : Algebra K (TripleChart.Jets k (A a) d) := (Overlap.triple k R (A a) d).toAlgebra
    letI : Module K (m → TripleChart.Jets k (A a) d) := columns K (TripleChart.Jets k (A a) d) m
    Pull (pt k R d i) M →ₗ[K] (m → TripleChart.Jets k (A a) d) :=
  letI : Algebra K (TripleChart.Jets k (A a) d) := (Overlap.triple k R (A a) d).toAlgebra
  Glue.read (pt k R d i) (pt k (A a) d i) (pt_map k d i) (F.frame a)

theorem read_edge (i j : Fin 3) (a : s) (x : Pull (pt k R d j) M) :
    tripleRead F d i a (edge F hc fc edges d i j x) =
      ((GraphShear.face k (A a) i j).mapMatrix (matrix F d a)).mulVecLin
        (tripleRead F d j a x) := by
  letI : Algebra K (TripleChart.Jets k (A a) d) := (Overlap.triple k R (A a) d).toAlgebra
  exact read_global F hc fc edges d a (GraphShear.face k R i j)
    (pt k R d j) (pt k R d i) (face_right k R d i j) (face_left k R d i j)
    (GraphShear.face k (A a) i j) (RingHom.congr_fun (Overlap.face k R (A a) d i j))
    (pt k (A a) d j) (pt k (A a) d i) (pt_map k d j) (pt_map k d i)
    (face_right k (A a) d i j) (face_left k (A a) d i j) x

theorem cocycle :
    (edge F hc fc edges d 1 2).trans (edge F hc fc edges d 0 1) =
      edge F hc fc edges d 0 2 := by
  letI alg (a : s) : Algebra K (TripleChart.Jets k (A a) d) :=
    (Overlap.triple k R (A a) d).toAlgebra
  letI mods (a : s) : Module K (m → TripleChart.Jets k (A a) d) := columns K (TripleChart.Jets k (A a) d) m
  have hl (a : s) : IsLocalizedModule (.powers (pt k R d 0 a.val)) (tripleRead F d 0 a) := by
    letI := F.loc a
    letI := local_triple k R d (A a) a.val
    exact read_local (pt k R d 0) (pt k (A a) d 0) (pt_map k d 0) (F.frame a) _
  apply LinearEquiv.ext
  intro x
  apply detect (N := fun a => m → TripleChart.Jets k (A a) d) F.spans (pt k R d 0) (tripleRead F d 0) hl
  intro a
  have h := (chart_laws F hc fc d a).1
  unfold GraphShear.cocycle at h
  rw [LinearEquiv.trans_apply,read_edge,read_edge,read_edge]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,h]

end
end GLCJet.Law
