import GLCAmitsurCofaceAlgebra
import Mathlib.RingTheory.Flat.Stability

/-! Move a newly adjoined factor to the requested insertion position. -/
open scoped TensorProduct
namespace GLCAmitsurCofaceFlat
open GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The actual adjacent swap on the upper two factors. -/
def swapFront (n : ℕ) : power A B (n+2) ≃ₐ[A] power A B (n+2) :=
  let a := Algebra.TensorProduct.assoc A B B (power A B n)
  a.symm.trans ((Algebra.TensorProduct.congr (Algebra.TensorProduct.comm A B B)
    (AlgEquiv.refl : power A B n ≃ₐ[A] power A B n)).trans a)

theorem swapFront_tmul (n : ℕ) (b c : B) (x : power A B n) :
    swapFront A B n (b ⊗ₜ[A] (c ⊗ₜ[A] x)) = c ⊗ₜ[A] (b ⊗ₜ[A] x) := rfl

/-- Move the first factor to a position counted from the left. -/
def moveFront : (n i : ℕ) → power A B (n+1) ≃ₐ[A] power A B (n+1)
  | _, 0 => AlgEquiv.refl
  | 0, _+1 => AlgEquiv.refl
  | n+1, i+1 => (swapFront A B n).trans
      (Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[A] B) (moveFront n i))

theorem moveFront_zero (n : ℕ) (x : power A B (n+1)) :
    moveFront A B n 0 x = x := by
  cases n <;> rfl

theorem moveFront_succ (n i : ℕ) (b c : B) (x : power A B n) :
    moveFront A B (n+1) (i+1) (b ⊗ₜ[A] (c ⊗ₜ[A] x)) =
      c ⊗ₜ[A] moveFront A B n i (b ⊗ₜ[A] x) := rfl

/-- Conjugation by the permutation realizes the specified algebra insertion. -/
theorem moveFront_insert (n i : ℕ) (x : power A B n) :
    moveFront A B n i ((1 : B) ⊗ₜ[A] x) = insert A B n i x := by
  induction n generalizing i with
  | zero => cases i <;> rfl
  | succ n ih =>
    cases i with
    | zero => rw [moveFront_zero, insert_zero_apply]
    | succ i =>
      let f : (B ⊗[A] power A B n) →ₐ[A] power A B (n+2) :=
        (moveFront A B (n+1) (i+1)).toAlgHom.comp Algebra.TensorProduct.includeRight
      have h : f = insert A B (n+1) (i+1) := by
        apply AlgHom.toLinearMap_injective
        apply TensorProduct.ext'
        intro c y
        change moveFront A B (n+1) (i+1) ((1 : B) ⊗ₜ[A] (c ⊗ₜ[A] y)) = insert A B (n+1) (i+1) (c ⊗ₜ[A] y)
        rw [moveFront_succ, ih i, insert_succ_tmul]
      exact DFunLike.congr_fun h x

/-- The base-change tensor on the source stage, carried to the target. -/
def baseChange (n i : ℕ) : (power A B n) ⊗[A] B ≃ₐ[A] power A B (n+1) :=
  (Algebra.TensorProduct.comm A (power A B n) B).trans (moveFront A B n i)

theorem baseChange_unit (n i : ℕ) (x : power A B n) :
    baseChange A B n i (x ⊗ₜ[A] (1 : B)) = insert A B n i x :=
  moveFront_insert A B n i x

/-- The source-stage scalar action is the action through the coface. -/
def baseChangeLinear (n i : ℕ) :
    letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n i).toAlgebra
    (power A B n) ⊗[A] B ≃ₗ[power A B n] power A B (n+1) := by
  letI : Algebra (power A B n) (power A B (n+1)) := (insert A B n i).toAlgebra
  exact
    { (baseChange A B n i).toEquiv with
      map_add' := map_add (baseChange A B n i)
      map_smul' := fun x y => by
        change baseChange A B n i (x • y) = x • baseChange A B n i y
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        change baseChange A B n i (x ⊗ₜ[A] (1 : B)) * baseChange A B n i y =
          insert A B n i x * baseChange A B n i y
        rw [baseChange_unit] }

/-- Insertion is flat over the source stage, with its actual induced action. -/
theorem face_flat [Module.Flat A B] (n : ℕ) (i : Fin (n+1)) :
    letI : Algebra (power A B n) (power A B (n+1)) := (face A B n i).toAlgebra
    Module.Flat (power A B n) (power A B (n+1)) := by
  letI : Algebra (power A B n) (power A B (n+1)) := (face A B n i).toAlgebra
  exact Module.Flat.of_linearEquiv (baseChangeLinear A B n i).symm

end
end GLCAmitsurCofaceFlat
