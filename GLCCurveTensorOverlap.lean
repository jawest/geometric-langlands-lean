import GLCCurveDescentFunctor
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Tensor of transition maps on principal overlaps

For chart j, the i-localized tensor of two j-modules is the tensor over A
of their i-localizations. The coefficient multiplication is invertible since
R i is a localization. This lets us tensor the two actual transition squares
of descent arrows, with the chart tensor still taken over R j.
-/

open TensorProduct
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 5000

variable {A : Type u} [CommRing A] {s : Set A} (R : s → Type u)
  [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)] (i j : s)

section Pair
variable (P Q : Type u) [AddCommGroup P] [AddCommGroup Q]
  [Module A P] [Module A Q] [Module (R j) P] [Module (R j) Q]
  [IsScalarTower A (R j) P] [IsScalarTower A (R j) Q]

def pairTensor :
    ((R i ⊗[A] P) ⊗[A] (R i ⊗[A] Q)) ≃ₗ[A] (R i ⊗[A] (P ⊗[R j] Q)) :=
  (tensorTensorTensorComm A (R i) P (R i) Q).trans (TensorProduct.congr
    ((IsLocalization.moduleLid (.powers i.val) (R i) (R i)).restrictScalars A)
    ((IsLocalization.moduleTensorEquiv (.powers j.val) (R j) P Q).symm.restrictScalars A))

theorem pairTensor_tmul (a b : R i) (x : P) (y : Q) :
    pairTensor R i j P Q ((a ⊗ₜ[A] x) ⊗ₜ[A] (b ⊗ₜ[A] y)) =
      (a * b) ⊗ₜ[A] (x ⊗ₜ[R j] y) := rfl

variable {P Q} {P' Q' : Type u} [AddCommGroup P'] [AddCommGroup Q']
  [Module A P'] [Module A Q'] [Module (R j) P'] [Module (R j) Q']
  [IsScalarTower A (R j) P'] [IsScalarTower A (R j) Q']

theorem pairTensor_map (f : P →ₗ[R j] P') (g : Q →ₗ[R j] Q')
    (x : R i ⊗[A] P) (y : R i ⊗[A] Q) :
    ((TensorProduct.map f g).restrictScalars A).lTensor (R i)
      (pairTensor R i j P Q (x ⊗ₜ[A] y)) =
    pairTensor R i j P' Q' (((f.restrictScalars A).lTensor (R i) x) ⊗ₜ[A]
      ((g.restrictScalars A).lTensor (R i) y)) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, add_tmul, ha, hb]
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add b c hb hc => simp only [map_add, tmul_add, hb, hc]
    | tmul b n => rfl
end Pair

variable {k : Type u} [CommRing k] [Algebra k A] [∀ i, Algebra k (R i)]
  [∀ i, IsScalarTower k A (R i)]

def tensorTransition (X Y : Charts k R) :
    (R i ⊗[A] (X.M j ⊗[R j] Y.M j)) ≃ₗ[A] (R j ⊗[A] (X.M i ⊗[R i] Y.M i)) :=
  (pairTensor R i j (X.M j) (Y.M j)).symm.trans
    ((TensorProduct.congr (X.T.map i j) (Y.T.map i j)).trans
      (pairTensor R j i (X.M i) (Y.M i)))

theorem tensorTransition_pair (X Y : Charts k R) (x : R i ⊗[A] X.M j) (y : R i ⊗[A] Y.M j) :
    tensorTransition R i j X Y (pairTensor R i j _ _ (x ⊗ₜ[A] y)) =
    pairTensor R j i _ _ (X.T.map i j x ⊗ₜ[A] Y.T.map i j y) := by
  rw [tensorTransition, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul]

/-- The square required in Family.square for tensor arrows on the whole double localization. -/
theorem tensorTransition_square {X Y X' Y' : Charts k R} (f : Family X X') (g : Family Y Y')
    (z : R i ⊗[A] (X.M j ⊗[R j] Y.M j)) :
    tensorTransition R i j X' Y'
      (((TensorProduct.map (f.lin j) (g.lin j)).restrictScalars A).lTensor (R i) z) =
    ((TensorProduct.map (f.lin i) (g.lin i)).restrictScalars A).lTensor (R j)
      (tensorTransition R i j X Y z) := by
  obtain ⟨t, rfl⟩ := (pairTensor R i j (X.M j) (Y.M j)).surjective z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    rw [pairTensor_map, tensorTransition_pair, tensorTransition_pair, pairTensor_map,
      f.square, g.square]

end
end GLCCurveDescent
