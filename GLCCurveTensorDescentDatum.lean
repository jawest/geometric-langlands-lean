import GLCCurveTensorHorizontal
import GLCCurveDescentRestriction

/-!
# Tensor of ordinary principal-cover module descent data

Compare the explicit overlap transition with restriction of the tensor of
invariant sections. Both scalar laws and the ordered triple cocycle are
proved on the actual pointwise tensor. This file does not compare the
connection operators or assert monoidal descent.
-/

open TensorProduct
namespace GLCCurveDescent
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (X Y : Charts k R)

theorem tensorTransition_invariant (i j : s) (b : R i) (c : R j)
    (m : Fixed X) (n : Fixed Y) :
    tensorTransition R i j X Y
      (b ⊗ₜ[A] ((c • m.val j) ⊗ₜ[R j] n.val j)) =
    c ⊗ₜ[A] ((b • m.val i) ⊗ₜ[R i] n.val i) := by
  calc
    tensorTransition R i j X Y
        (b ⊗ₜ[A] ((c • m.val j) ⊗ₜ[R j] n.val j)) =
      tensorTransition R i j X Y (pairTensor R i j _ _
        ((b ⊗ₜ[A] (c • m.val j)) ⊗ₜ[A] ((1 : R i) ⊗ₜ[A] n.val j))) := by
          rw [pairTensor_tmul, mul_one]
    _ = pairTensor R j i _ _
        ((c ⊗ₜ[A] (b • m.val i)) ⊗ₜ[A] ((1 : R j) ⊗ₜ[A] n.val i)) := by
          rw [tensorTransition_pair, transition X i j b c m]
          have h := transition Y i j (1 : R i) (1 : R j) n
          simpa only [one_smul] using congrArg
            (fun v => pairTensor R j i (X.M i) (Y.M i)
              ((c ⊗ₜ[A] (b • m.val i)) ⊗ₜ[A] v)) h
    _ = c ⊗ₜ[A] ((b • m.val i) ⊗ₜ[R i] n.val i) := by
          rw [pairTensor_tmul, mul_one]

/-- Compare a localized tensor of descended invariant sections with the
tensor of the original chart modules. The comparison is over the chart ring. -/
def invariantTensorCompare (i : s) :
    (R i ⊗[A] (Fixed X ⊗[A] Fixed Y)) ≃ₗ[R i] (X.M i ⊗[R i] Y.M i) :=
  (TensorProduct.AlgebraTensorModule.distribBaseChange A (R i) (Fixed X) (Fixed Y)).trans
    (TensorProduct.congr (patch X i) (patch Y i))

theorem invariantTensorCompare_tmul (i : s) (b : R i) (m : Fixed X) (n : Fixed Y) :
    invariantTensorCompare R X Y i (b ⊗ₜ[A] (m ⊗ₜ[A] n)) =
    (b • m.val i) ⊗ₜ[R i] n.val i := by
  change TensorProduct.congr (patch X i) (patch Y i)
    ((b ⊗ₜ[A] m) ⊗ₜ[R i] ((1 : R i) ⊗ₜ[A] n)) = _
  rw [TensorProduct.congr_tmul, patch, GLCCurvePairwise.chart_tmul,
    patch, GLCCurvePairwise.chart_tmul, one_smul]

/-- Tensor and restriction agree on the full actual double localization. -/
theorem invariantTensor_square (i j : s)
    (z : R i ⊗[A] (R j ⊗[A] (Fixed X ⊗[A] Fixed Y))) :
    tensorTransition R i j X Y
      (((invariantTensorCompare R X Y j).toLinearMap.restrictScalars A).lTensor (R i) z) =
      (((invariantTensorCompare R X Y i).toLinearMap.restrictScalars A).lTensor (R j)
        (TensorProduct.leftComm A (R i) (R j) (Fixed X ⊗[A] Fixed Y) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul c w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul m n =>
        rw [LinearMap.lTensor_tmul, TensorProduct.leftComm_tmul, LinearMap.lTensor_tmul]
        change tensorTransition R i j X Y
          (b ⊗ₜ[A] invariantTensorCompare R X Y j (c ⊗ₜ[A] (m ⊗ₜ[A] n))) =
          c ⊗ₜ[A] invariantTensorCompare R X Y i (b ⊗ₜ[A] (m ⊗ₜ[A] n))
        rw [invariantTensorCompare_tmul, invariantTensorCompare_tmul,
          tensorTransition_invariant]

end
end GLCCurveDescent

open TensorProduct GLCCurvePairwise
namespace GLCCurveDescent
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (X Y : Charts k R)

local notation "V" => (fun l => X.M l ⊗[R l] Y.M l)

theorem tensorTransition_left (i j : s) (a : R i) (z : R i ⊗[A] V j) :
    tensorTransition R i j X Y (a • z) =
      side A R V j i a (tensorTransition R i j X Y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b w =>
    obtain ⟨t,rfl⟩ := (invariantTensorCompare R X Y j).surjective w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, smul_add, map_add, hx, hy]
    | tmul c v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, smul_add, map_add, hx, hy]
      | tmul m n =>
        rw [invariantTensorCompare_tmul, TensorProduct.smul_tmul', smul_eq_mul,
          tensorTransition_invariant, tensorTransition_invariant]
        change c ⊗ₜ[A] (((a * b) • m.val i) ⊗ₜ[R i] n.val i) =
          c ⊗ₜ[A] (a • ((b • m.val i) ⊗ₜ[R i] n.val i))
        rw [mul_smul, TensorProduct.smul_tmul']

theorem tensorTransition_right (i j : s) (a : R j) (z : R i ⊗[A] V j) :
    tensorTransition R i j X Y (side A R V i j a z) =
      a • (tensorTransition R i j X Y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul b w =>
    obtain ⟨t,rfl⟩ := (invariantTensorCompare R X Y j).surjective w
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, smul_add, map_add, hx, hy]
    | tmul c v =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, smul_add, map_add, hx, hy]
      | tmul m n =>
        rw [invariantTensorCompare_tmul]
        change tensorTransition R i j X Y
          (b ⊗ₜ[A] (a • ((c • m.val j) ⊗ₜ[R j] n.val j))) =
          a • tensorTransition R i j X Y
            (b ⊗ₜ[A] ((c • m.val j) ⊗ₜ[R j] n.val j))
        rw [TensorProduct.smul_tmul', ← mul_smul, tensorTransition_invariant,
          tensorTransition_invariant, TensorProduct.smul_tmul', smul_eq_mul]

end
end GLCCurveDescent

open TensorProduct
namespace GLCCurveDescent
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (X Y : Charts k R)

local notation "V" => fun l => X.M l ⊗[R l] Y.M l
local notation "T" => fun a b => tensorTransition R a b X Y

/-- The explicit ordered tensor transition satisfies the triple cocycle, not
just the corresponding statement for a transported category structure. -/
theorem tensorTransition_triple (i j l : s) (z : R i ⊗[A] (R j ⊗[A] V l)) :
    (T i j).toLinearMap.lTensor (R l)
      (TensorProduct.leftComm A (R i) (R l) (V j)
        ((T j l).toLinearMap.lTensor (R i) z)) =
    TensorProduct.leftComm A (R j) (R l) (V i)
      ((T i l).toLinearMap.lTensor (R j) (TensorProduct.leftComm A (R i) (R j) (V l) z)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul c w =>
      obtain ⟨v, rfl⟩ := (invariantTensorCompare R X Y l).surjective w
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul d q =>
        induction q using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
        | tmul m n =>
          rw [invariantTensorCompare_tmul,
            LinearMap.lTensor_tmul, LinearEquiv.coe_coe, tensorTransition_invariant,
            TensorProduct.leftComm_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
            tensorTransition_invariant, TensorProduct.leftComm_tmul,
            LinearMap.lTensor_tmul, LinearEquiv.coe_coe, tensorTransition_invariant,
            TensorProduct.leftComm_tmul]

end
end GLCCurveDescent

open TensorProduct GLCCurvePairwise
namespace GLCCurveDescent
noncomputable section
universe u

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
  {s : Set A} [Finite s] (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)]
  (X Y : Charts k R)

local notation "V" => (fun l => X.M l ⊗[R l] Y.M l)

/-- The explicit pointwise tensor transition is complete ordinary module
descent data. This packages the two scalar laws, diagonal, and triple cocycle. -/
def tensorTransitions : Transitions A R V where
  map i j := tensorTransition R i j X Y
  left := tensorTransition_left R X Y
  right := tensorTransition_right R X Y
  diagonal i z := by rw [transition_diagonal]
  cocycle := tensorTransition_triple R X Y

end
end GLCCurveDescent
