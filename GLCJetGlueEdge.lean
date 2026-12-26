import GLCJetGlueMatrix
import GLCJetGlueOpen
import GLCJetOverlapCover

/-! A supplied transition of the original frames suffices to check the
numerator test on the jet overlap. There is no jet matching hypothesis. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Glue
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1600
set_option synthInstance.maxHeartbeats 210000
open LocalChart ChartComparison
open Overlap (pair Frames coords)

variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
  {M : Type} [AddCommGroup M] [Module R M] {m : Type} [Fintype m] [DecidableEq m]
  {s : Set R} {A : s → Type} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
  [∀ i, Algebra R (A i)] [∀ i, IsScalarTower k R (A i)] [∀ i, Algebra ℚ (A i)]
  {C : M →+ (Ω[R⁄k] ⊗[R] M)}
variable (F : Frames C m A) (d : ℕ)
local notation "J" => Jets k R d
local notation "L" => AlgHom.toRingHom (left k R d)
local notation "D₁" => AlgHom.toRingHom (right k R d)

def pullModule {B P : Type} [CommRing B] [CommRing P] (p : B →+* P) (Z : Type) [AddCommGroup Z] [Module B Z] : Module P (Pull p Z) :=
  letI := p.toAlgebra
  inferInstanceAs (Module P (P ⊗[B] Z))

attribute [local instance] pullModule

def localLeft (i : s) :
    letI := (pair k R (A i) d).toAlgebra
    Pull L M →ₗ[J] (m → Jets k (A i) d) :=
  letI := (pair k R (A i) d).toAlgebra
  read L (left k (A i) d).toRingHom (Overlap.left k R (A i) d) (F.frame i)

def localRight (i : s) :
    letI := (pair k R (A i) d).toAlgebra
    Pull D₁ M →ₗ[J] (m → Jets k (A i) d) :=
  letI := (pair k R (A i) d).toAlgebra
  read D₁ (right k (A i) d).toRingHom (Overlap.right k R (A i) d) (F.frame i)

def matrix (i : s) := via k (A i) (F.conn i) (F.chart i) d

theorem unit (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc) (i : s) :
    IsUnit (matrix F d i) :=
  jet_unit k (A i) d _ (ChartComparison.properties k (A i) (F.conn i) (F.rule i)
    (Overlap.restriction_flat k R (A i) (F.frame i) C (F.conn i) hc (F.rule i)
      (F.agrees i) fc) (F.chart i) d).2.1

/-- Only ordinary overlap data, allowing a different localization model per edge. -/
inductive Edge (F : Frames C m A) (i j : s) : Prop where
  | mk (S : Type) [CommRing S] [Algebra k S] [Algebra R S]
      [Algebra (A i) S] [Algebra (A j) S] [IsScalarTower k R S]
      [IsScalarTower k (A i) S] [IsScalarTower k (A j) S]
      [IsScalarTower R (A i) S] [IsScalarTower R (A j) S]
      [IsLocalization.Away (algebraMap R (A i) j.val) S] [Algebra ℚ S]
      (G : (Matrix m m S)ˣ)
      (agree : ∀ x, G.val.mulVecLin (coords R (A i) S (F.frame i) x) =
        coords R (A j) S (F.frame j) x)

theorem pasting (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc)
    (i j : s) (E : Edge F i j) (x : Pull D₁ M) (y : Pull L M) (c : J) :
    letI := (pair k R (A i) d).toAlgebra
    letI := (pair k R (A j) d).toAlgebra
    localLeft F d i y = c • (matrix F d i).mulVecLin (localRight F d i x) →
    ∃ n : ℕ, L i.val ^ n • localLeft F d j y =
      L i.val ^ n • (c • (matrix F d j).mulVecLin (localRight F d j x)) := by
  cases E with
  | mk S G agree =>
    letI := (pair k R (A i) d).toAlgebra
    letI := (pair k R (A j) d).toAlgebra
    let f := pair k (A i) S d
    let g := pair k (A j) S d
    have sq : f.comp (pair k R (A i) d) = g.comp (pair k R (A j) d) := by
      apply jet_hom_ext k R d
      · intro z
        simp only [f,g,RingHom.comp_apply,Overlap.left,← IsScalarTower.algebraMap_apply]
      · intro z
        simp only [f,g,RingHom.comp_apply,Overlap.right,← IsScalarTower.algebraMap_apply]
    have comm (z : J) : f (algebraMap J (Jets k (A i) d) z) =
        g (algebraMap J (Jets k (A j) d) z) := DFunLike.congr_fun sq z
    have loc : letI := g.toAlgebra
               IsLocalization.Away (algebraMap J (Jets k (A j) d) (L i.val)) (Jets k S d) := by
      letI := (Overlap.double_open F i j S).2
      letI := g.toAlgebra
      change IsLocalization.Away (pair k R (A j) d (left k R d i.val)) (Jets k S d)
      rw [Overlap.left]
      exact local_pair k (A j) d S _
    have a := move f g comm (F.frame i) (F.frame j) G.val agree L
      (left k (A i) d).toRingHom (left k (A j) d).toRingHom (left k S d).toRingHom
      (Overlap.left k R (A i) d) (Overlap.left k R (A j) d)
      (Overlap.left k (A i) S d) (Overlap.left k (A j) S d) y
    have b := move f g comm (F.frame i) (F.frame j) G.val agree D₁
      (right k (A i) d).toRingHom (right k (A j) d).toRingHom (right k S d).toRingHom
      (Overlap.right k R (A i) d) (Overlap.right k R (A j) d)
      (Overlap.right k (A i) S d) (Overlap.right k (A j) S d) x
    have ht := Overlap.compare k (A i) S R (A j) C hc fc (F.frame i) (F.frame j)
      (F.conn i) (F.conn j) (F.rule i) (F.rule j) (F.agrees i) (F.agrees j)
      G.val agree (F.chart i) (F.chart j) (algebraMap R (A i) j.val) d
    exact clear_on f g comm (L i.val) c loc (matrix F d i) (matrix F d j)
      _ _ _ _ _ _ a b ht

end
end GLCJet.Glue
