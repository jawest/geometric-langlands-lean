import GLCAmitsurAllDegrees
import Mathlib.RingTheory.TensorProduct.Basic

/-! Individually indexed cofaces on right-associated algebra
tensor powers; typed faces are obtained by restricting the insertion index. -/
open TensorProduct
open scoped TensorProduct
namespace GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

structure Stage (A : Type u) [CommRing A] where
  carrier : Type u
  [ring : CommRing carrier]
  [algebra : Algebra A carrier]

attribute [instance] Stage.ring Stage.algebra

instance stageCoeSort {A : Type u} [CommRing A] : CoeSort (Stage A) (Type u) :=
  ⟨Stage.carrier⟩

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- The zeroth power is the base ring, and the new factor is on the left. -/
def power : ℕ → Stage A
  | 0 => ⟨A⟩
  | n+1 => ⟨B ⊗[A] (power n)⟩

/-- Insertion is recursive from the left. Outside the valid range it
inserts at the right end; the face API below restricts to valid indices. -/
def insert : (n i : ℕ) → power A B n →ₐ[A] power A B (n+1)
  | _, 0 => Algebra.TensorProduct.includeRight
  | 0, _+1 => Algebra.TensorProduct.includeRight
  | n+1, i+1 => Algebra.TensorProduct.map (AlgHom.id A B) (insert n i)

def face (n : ℕ) (i : Fin (n+1)) : power A B n →ₐ[A] power A B (n+1) :=
  insert A B n i

theorem insert_zero_apply (n : ℕ) (x : power A B n) :
    insert A B n 0 x = ((1 : B) ⊗ₜ[A] x : B ⊗[A] (power A B n)) := by
  cases n <;> rfl

theorem insert_succ_tmul (n i : ℕ) (b : B) (x : power A B n) :
    insert A B (n+1) (i+1) ((b ⊗ₜ[A] x : B ⊗[A] (power A B n))) =
      ((b ⊗ₜ[A] insert A B n i x : B ⊗[A] (power A B (n+1)))) := rfl

/-- The coface identity on the nose for all valid positions; no splitting
of the covering map is assumed. -/
theorem insert_comm (n i j : ℕ) (hij : i≤j) (hj : j≤n) :
    (insert A B (n+1) (j+1)).comp (insert A B n i) =
      (insert A B (n+1) i).comp (insert A B n j) := by
  induction n generalizing i j with
  | zero =>
    have hj' : j=0 := by omega
    have hi' : i=0 := by omega
    subst i
    subst j
    apply DFunLike.ext
    intro x
    change insert A B 1 1 (insert A B 0 0 x) = insert A B 1 0 (insert A B 0 0 x)
    simp only [insert_zero_apply, insert_succ_tmul]
  | succ n ih =>
    cases i with
    | zero =>
      apply DFunLike.ext
      intro x
      change insert A B (n+1+1) (j+1) (insert A B (n+1) 0 x) =
        insert A B (n+1+1) 0 (insert A B (n+1) j x)
      simp only [insert_zero_apply, insert_succ_tmul]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        apply AlgHom.toLinearMap_injective
        apply TensorProduct.ext'
        intro b x
        change insert A B (n+1+1) (j+1+1)
            (insert A B (n+1) (i+1) ((b ⊗ₜ[A] x : B ⊗[A] (power A B n)))) =
          insert A B (n+1+1) (i+1) (insert A B (n+1) (j+1)
            ((b ⊗ₜ[A] x : B ⊗[A] (power A B n))))
        rw [insert_succ_tmul, insert_succ_tmul, insert_succ_tmul, insert_succ_tmul]
        exact congrArg (fun y => (b ⊗ₜ[A] y : B ⊗[A] (power A B (n+1+1))))
          (DFunLike.congr_fun (ih i j (by omega) (by omega)) x)

/-- Typed coface equation: inserting at `i` and then at `j+1` is the
same as inserting at `j` and then at `i`, when `i ≤ j`. -/
theorem face_comm (n : ℕ) (i j : Fin (n+1)) (hij : i ≤ j) :
    (face A B (n+1) j.succ).comp (face A B n i) =
      (face A B (n+1) i.castSucc).comp (face A B n j) :=
  insert_comm A B n i j hij (Nat.le_of_lt_succ j.isLt)

end
end GLCAmitsurCofaceAlgebra
