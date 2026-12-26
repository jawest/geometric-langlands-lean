import GLCJetReverseRecover
import GLCJetLawSingle

/-! Reading the first jet of a descended transport in the supplied frames. -/
open TensorProduct KaehlerDifferential GLCCurveConnectionGlue
namespace GLCJet.Reverse
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 3200
set_option synthInstance.maxHeartbeats 210000
open LocalChart ChartComparison Glue Law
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

theorem first_vector (k B : Type) [CommRing k] [CommRing B] [Algebra k B]
    (U : (m → B) →+ (Ω[B⁄k] ⊗[B] (m → B))) (hu : Leibniz k B (m → B) U)
    (v : m → B) (i : m) :
    (firstJet k B U).mulVecLin (fun j => Diagonal.right k B (v j)) i =
      Diagonal.left k B (v i) + Diagonal.cotangentInclusion k B (entry k B i (U v)) := by
  rw [firstJet,Matrix.mulVecLin_apply,Matrix.add_mulVec,Matrix.one_mulVec,Pi.add_apply,
    FrameNatural.read k B U hu,map_add,← Diagonal.right_sub_left,map_sum]
  simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Matrix.of_apply,
    FrameNatural.forms,GraphShear.cotangent_right]
  abel

omit [∀ i, Algebra ℚ (A i)] in
theorem pack_entry (a : s) (i : m) (t : Ω[R⁄k] ⊗[R] M) :
    localLeft F 1 a (pack k R M t) i =
      Diagonal.cotangentInclusion k (A a)
        (Overlap.project k R (A a) (A a) (F.frame a) t i) := by
  letI := (pair k R (A a) 1).toAlgebra
  induction t using TensorProduct.induction_on with
  | zero => simp [Overlap.project]
  | add x y hx hy => rw [map_add,map_add,Pi.add_apply,hx,hy,Overlap.project_add,map_add]
  | tmul w x =>
    rw [pack_pure,map_smul,Pi.smul_apply,Overlap.project_pure,Diagonal.cotangent_left]
    unfold localLeft
    rw [read_gen,Algebra.smul_def]
    change pair k R (A a) 1 (Diagonal.cotangentInclusion k R w) * _ = _
    rw [Overlap.inc,mul_comm]
    rfl

include hc fc in
theorem matrix_one (i : s) : matrix F 1 i = firstJet k (A i) (F.conn i) := by
  have a := (ChartComparison.properties k (A i) (F.conn i) (F.rule i)
    (Overlap.restriction_flat k R (A i) (F.frame i) C (F.conn i) hc (F.rule i)
      (F.agrees i) fc) (F.chart i) 1).2.2 (le_refl 1)
  refine Eq.trans ?_ a
  ext j b
  change matrix F 1 i j b = GraphShear.cut k (A i) (le_refl 1) (matrix F 1 i j b)
  obtain ⟨z,hz⟩ := Ideal.Quotient.mk_surjective (matrix F 1 i j b)
  rw [← hz]
  rfl

end
end GLCJet.Reverse
