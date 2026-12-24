import GLCCurveTensorHorizontal

/-!
Conjugation preserves horizontality. Apply it to the two actual pairTensor
identifications on a principal overlap, avoiding expansion of the underlying
localization equivalences in the proof of the horizontal composition law.
-/

open TensorProduct GLCCurveConnectionGlue GLCCurvePairwise
namespace GLCCurveDescent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 5000

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

theorem conjugate_horizontal {M N P Q : Type u}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q]
    (e : M ≃ₗ[A] P) (f : N ≃ₗ[A] Q) (t : M ≃ₗ[A] N) (t' : P ≃ₗ[A] Q)
    (C : M →+ (Ω[A⁄k] ⊗[A] M)) (D : N →+ (Ω[A⁄k] ⊗[A] N))
    (ht : Horizontal C D t.toLinearMap) (comm : ∀ x, t' (e x) = f (t x)) :
    Horizontal (carry e C) (carry f D) t'.toLinearMap := by
  have eq : t' = e.symm.trans (t.trans f) := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [comm, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rfl
  rw [eq]
  exact compose_horizontal (carry_back e C) (compose_horizontal ht (carry_forward f D))

variable {s : Set A} (R : s → Type u) [∀ i, CommRing (R i)] [∀ i, Algebra A (R i)]
  [∀ i : s, IsLocalization (.powers i.val) (R i)]
  [∀ i, Algebra k (R i)] [∀ i, IsScalarTower k A (R i)] (i j : s) (X Y : Charts k R)


def overlapOperator : (R i ⊗[A] (X.M j ⊗[R j] Y.M j)) →+ (Ω[A⁄k] ⊗[A] (R i ⊗[A] (X.M j ⊗[R j] Y.M j))) :=
  carry (k := k) (A := A) (M := ((R i ⊗[A] X.M j) ⊗[A] (R i ⊗[A] Y.M j))) (N := (R i ⊗[A] (X.M j ⊗[R j] Y.M j)))
    (pairTensor R i j (X.M j) (Y.M j)) (overlapProduct R i j X Y)

theorem tensorTransition_horizontal :
    Horizontal (k := k) (A := A) (M := (R i ⊗[A] (X.M j ⊗[R j] Y.M j))) (N := (R j ⊗[A] (X.M i ⊗[R i] Y.M i)))
      (overlapOperator R i j X Y) (overlapOperator R j i X Y)
      (tensorTransition R i j X Y).toLinearMap := by
  have h := conjugate_horizontal (k := k) (A := A)
    (M := ((R i ⊗[A] X.M j) ⊗[A] (R i ⊗[A] Y.M j))) (N := ((R j ⊗[A] X.M i) ⊗[A] (R j ⊗[A] Y.M i))) (P := (R i ⊗[A] (X.M j ⊗[R j] Y.M j))) (Q := (R j ⊗[A] (X.M i ⊗[R i] Y.M i)))
    (pairTensor R i j (X.M j) (Y.M j)) (pairTensor R j i (X.M i) (Y.M i))
    (TensorProduct.congr (X.T.map i j) (Y.T.map i j))
    (tensorTransition R i j X Y)
    (overlapProduct R i j X Y) (overlapProduct R j i X Y)
    (transition_horizontal R i j X Y)
  apply h
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y => exact tensorTransition_pair R i j X Y x y

end
end GLCCurveDescent
