import GLCJetGlueEdge
import GLCJetGlueDescent

/-! Effective transport on the two endpoint pullbacks on an affine jet ring. -/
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

attribute [local instance] pullModule

/-- At every finite order, the transport from the right fibre to the left
fibre is uniquely specified by its actual restrictions in the given frames.
The cover and ordinary transitions are supplied, not their jet lifts. -/
theorem effective (hc : Leibniz k R M C) (fc : GLCCurveFlat.Flat C hc)
    (edges : ∀ i j : s, Edge F i j) :
    ∃! E : Pull D₁ M ≃ₗ[J] Pull L M, ∀ (i : s) (x : Pull D₁ M),
      localLeft F d i (E x) = (matrix F d i).mulVecLin (localRight F d i x) := by
  letI := F.finite
  letI alg (i : s) : Algebra J (Jets k (A i) d) := (pair k R (A i) d).toAlgebra
  letI loc (i : s) : IsLocalization.Away (L i.val) (Jets k (A i) d) := by
    letI := F.loc i
    exact local_pair k R d (A i) i.val
  letI l (i : s) : IsLocalizedModule (.powers (L i.val)) (localLeft F d i) :=
    read_local L (left k (A i) d).toRingHom (Overlap.left k R (A i) d) (F.frame i) _
  letI r (i : s) : IsLocalizedModule (.powers (L i.val)) (localRight F d i) :=
    read_local D₁ (right k (A i) d).toRingHom (Overlap.right k R (A i) d) (F.frame i) _
  have inj : Function.Injective L :=
    Function.LeftInverse.injective (show Function.LeftInverse (aug k R d) L from aug_left k R d)
  exact descend F.spans L inj (fun i => m → Jets k (A i) d) (localRight F d)
    (localLeft F d) (fun i => act J (matrix F d i) (unit F d hc fc i))
    (fun x i j y c => pasting F d hc fc i j (edges i j) x y c)

end
end GLCJet.Glue
