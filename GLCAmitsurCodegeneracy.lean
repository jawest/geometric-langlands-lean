import GLCAmitsurCofaceAlgebra

/-! Actual codegeneracies on the positive Amitsur tensor stages.
The two adjacent cofaces cancel an indicated multiplication. -/
open scoped TensorProduct
namespace GLCAmitsurCodegeneracy
open GLCAmitsurCofaceAlgebra TensorProduct
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

/-- Multiply the two leading B factors, retaining the remaining factors. -/
def mergeFront (n : ℕ) : power A B (n+2) →ₐ[A] power A B (n+1) :=
  Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (AlgHom.id A (power A B (n+1))) (fun _ _ => Commute.all _ _)

theorem mergeFront_tmul (n : ℕ) (b c : B) (x : power A B n) :
    mergeFront A B n (b ⊗ₜ[A] (c ⊗ₜ[A] x)) = (b*c) ⊗ₜ[A] x := by
  change Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft
    (AlgHom.id A (power A B (n+1))) _ (b ⊗ₜ[A] (c ⊗ₜ[A] x)) = _
  rw [Algebra.TensorProduct.lift_tmul]
  change ((b ⊗ₜ[A] (1 : power A B n)) * (c ⊗ₜ[A] x)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- Merge the two factors at indices i and i+1, with the same right-padding
convention as raw cofaces when i is outside its typed range. -/
def merge : (n i : ℕ) → power A B (n+2) →ₐ[A] power A B (n+1)
  | n, 0 => mergeFront A B n
  | 0, _+1 => mergeFront A B 0
  | n+1, i+1 => Algebra.TensorProduct.map (AlgHom.id A B) (merge n i)

def degeneracy (n : ℕ) (i : Fin (n+1)) : power A B (n+2) →ₐ[A] power A B (n+1) :=
  merge A B n i.val

theorem merge_zero (n : ℕ) : merge A B n 0 = mergeFront A B n := by cases n <;> rfl

theorem merge_succ_tmul (n i : ℕ) (b : B) (x : power A B (n+2)) :
    merge A B (n+1) (i+1) (b ⊗ₜ[A] x) = b ⊗ₜ[A] merge A B n i x := rfl

/-- Inserting a unit at the first of the two factors being merged
is a section of that codegeneracy. -/
theorem merge_insert_self (n i : ℕ) (hi : i≤n) :
    (merge A B n i).comp (insert A B (n+1) i) = AlgHom.id A _ := by
  induction n generalizing i with
  | zero =>
    have h : i=0 := by omega
    subst i
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro b x
    change merge A B 0 0 (insert A B 1 0 (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
    rw [insert_zero_apply, merge_zero, mergeFront_tmul, one_mul]
  | succ n ih =>
    cases i with
    | zero =>
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro b x
      change merge A B (n+1) 0 (insert A B (n+2) 0 (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
      rw [insert_zero_apply, merge_zero, mergeFront_tmul, one_mul]
    | succ i =>
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro b x
      change merge A B (n+1) (i+1) (insert A B (n+2) (i+1) (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
      rw [insert_succ_tmul, merge_succ_tmul]
      exact congrArg (fun y => b ⊗ₜ[A] y)
        (DFunLike.congr_fun (ih i (by omega)) x)

/-- Inserting a unit at the second factor is also a section. -/
theorem merge_insert_next (n i : ℕ) (hi : i≤n) :
    (merge A B n i).comp (insert A B (n+1) (i+1)) = AlgHom.id A _ := by
  induction n generalizing i with
  | zero =>
    have h : i=0 := by omega
    subst i
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro b x
    change merge A B 0 0 (insert A B 1 1 (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
    rw [insert_succ_tmul, insert_zero_apply, merge_zero, mergeFront_tmul, mul_one]
  | succ n ih =>
    cases i with
    | zero =>
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro b x
      change merge A B (n+1) 0 (insert A B (n+2) 1 (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
      rw [insert_succ_tmul, insert_zero_apply, merge_zero, mergeFront_tmul, mul_one]
    | succ i =>
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro b x
      change merge A B (n+1) (i+1) (insert A B (n+2) (i+1+1) (b ⊗ₜ[A] x)) = b ⊗ₜ[A] x
      rw [insert_succ_tmul, merge_succ_tmul]
      exact congrArg (fun y => b ⊗ₜ[A] y)
        (DFunLike.congr_fun (ih i (by omega)) x)

theorem degeneracy_face_pair (n : ℕ) (i : Fin (n+1)) :
    (degeneracy A B n i).comp (face A B (n+1) i.castSucc) = AlgHom.id A _ ∧
      (degeneracy A B n i).comp (face A B (n+1) i.succ) = AlgHom.id A _ :=
  ⟨merge_insert_self A B n i.val (Nat.le_of_lt_succ i.isLt),
    merge_insert_next A B n i.val (Nat.le_of_lt_succ i.isLt)⟩

/-- Insertion strictly before a merge shifts the location of the merge. -/
theorem merge_insert_before (n i j : ℕ) (hij : i≤j) (hj : j≤n) :
    (merge A B (n+1) (j+1)).comp (insert A B (n+2) i) =
      (insert A B (n+1) i).comp (merge A B n j) := by
  induction n generalizing i j with
  | zero =>
    have h : j=0 := by omega
    subst j
    have h : i=0 := by omega
    subst i
    apply DFunLike.ext
    intro x
    change merge A B 1 1 (insert A B 2 0 x) = insert A B 1 0 (merge A B 0 0 x)
    simp only [insert_zero_apply, merge_succ_tmul]
  | succ n ih =>
    cases i with
    | zero =>
      apply DFunLike.ext
      intro x
      change merge A B (n+1+1) (j+1) (insert A B (n+1+2) 0 x) =
        insert A B (n+2) 0 (merge A B (n+1) j x)
      simp only [insert_zero_apply, merge_succ_tmul]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        apply AlgHom.toLinearMap_injective
        apply TensorProduct.ext'
        intro b x
        change merge A B (n+1+1) (j+1+1) (insert A B (n+1+2) (i+1) (b ⊗ₜ[A] x)) =
          insert A B (n+2) (i+1) (merge A B (n+1) (j+1) (b ⊗ₜ[A] x))
        rw [insert_succ_tmul, merge_succ_tmul, merge_succ_tmul, insert_succ_tmul]
        exact congrArg (fun y => b ⊗ₜ[A] y)
          (DFunLike.congr_fun (ih i j (by omega) (by omega)) x)

/-- An insertion strictly after the two merged coordinates shifts the
 insertion location instead. -/
theorem merge_insert_after (n i j : ℕ) (hji : j < i) (hi : i≤n+1) :
    (merge A B (n+1) j).comp (insert A B (n+2) (i+1)) =
      (insert A B (n+1) i).comp (merge A B n j) := by
  have head (n k : ℕ) :
      (merge A B (n+1) 0).comp (insert A B (n+2) (k+1+1)) =
        (insert A B (n+1) (k+1)).comp (merge A B n 0) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul c x =>
      change merge A B (n+1) 0 (insert A B (n+2) (k+1+1) (b ⊗ₜ[A] (c ⊗ₜ[A] x))) =
        insert A B (n+1) (k+1) (merge A B n 0 (b ⊗ₜ[A] (c ⊗ₜ[A] x)))
      rw [insert_succ_tmul, insert_succ_tmul, merge_zero, mergeFront_tmul, merge_zero,
        mergeFront_tmul, insert_succ_tmul]
  induction n generalizing i j with
  | zero =>
    have hj : j=0 := by omega
    have hi' : i=1 := by omega
    subst j
    subst i
    exact head 0 0
  | succ n ih =>
    cases j with
    | zero =>
      cases i with
      | zero => omega
      | succ i => exact head (n+1) i
    | succ j =>
      cases i with
      | zero => omega
      | succ i =>
        apply AlgHom.toLinearMap_injective
        apply TensorProduct.ext'
        intro b x
        change merge A B (n+1+1) (j+1) (insert A B (n+1+2) (i+1+1) (b ⊗ₜ[A] x)) =
          insert A B (n+2) (i+1) (merge A B (n+1) (j+1) (b ⊗ₜ[A] x))
        rw [insert_succ_tmul, merge_succ_tmul, merge_succ_tmul, insert_succ_tmul]
        exact congrArg (fun y => b ⊗ₜ[A] y)
          (DFunLike.congr_fun (ih i j (by omega) (by omega)) x)

/-- The two multiplication routes satisfy the degeneracy-degeneracy
identity, with associativity exactly in the shared-factor case. -/
theorem merge_merge (n i j : ℕ) (hij : i≤j) (hj : j≤n) :
    (merge A B n j).comp (merge A B (n+1) i) =
      (merge A B n i).comp (merge A B (n+1) (j+1)) := by
  have assoc (n : ℕ) :
      (merge A B n 0).comp (merge A B (n+1) 0) =
        (merge A B n 0).comp (merge A B (n+1) 1) := by
    apply AlgHom.toLinearMap_injective
    apply TensorProduct.ext'
    intro b z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul c z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
      | tmul d x =>
        change merge A B n 0 (merge A B (n+1) 0 (b ⊗ₜ[A] (c ⊗ₜ[A] (d ⊗ₜ[A] x)))) =
          merge A B n 0 (merge A B (n+1) 1 (b ⊗ₜ[A] (c ⊗ₜ[A] (d ⊗ₜ[A] x))))
        simp only [merge_zero, mergeFront_tmul, merge_succ_tmul, mul_assoc]
  induction n generalizing i j with
  | zero =>
    have hj : j=0 := by omega
    have hi : i=0 := by omega
    subst j
    subst i
    exact assoc 0
  | succ n ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact assoc (n+1)
      | succ j =>
        apply AlgHom.toLinearMap_injective
        apply TensorProduct.ext'
        intro b z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul c x =>
          change merge A B (n+1) (j+1) (merge A B (n+2) 0 (b ⊗ₜ[A] (c ⊗ₜ[A] x))) =
            merge A B (n+1) 0 (merge A B (n+2) (j+1+1) (b ⊗ₜ[A] (c ⊗ₜ[A] x)))
          rw [merge_zero, mergeFront_tmul, merge_succ_tmul, merge_succ_tmul, merge_succ_tmul,
            merge_zero, mergeFront_tmul]
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        apply AlgHom.toLinearMap_injective
        apply TensorProduct.ext'
        intro b x
        change merge A B (n+1) (j+1) (merge A B (n+2) (i+1) (b ⊗ₜ[A] x)) =
          merge A B (n+1) (i+1) (merge A B (n+2) (j+1+1) (b ⊗ₜ[A] x))
        rw [merge_succ_tmul, merge_succ_tmul, merge_succ_tmul, merge_succ_tmul]
        exact congrArg (fun y => b ⊗ₜ[A] y)
          (DFunLike.congr_fun (ih i j (by omega) (by omega)) x)

end
end GLCAmitsurCodegeneracy
