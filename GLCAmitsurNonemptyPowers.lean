import GLCAmitsurCofaceAlgebra

/-! Remove the trailing base factor to compare with ordinary overlap models.
The positive stages begin with B, then B⊗B, then B⊗(B⊗B). -/
open scoped TensorProduct
namespace GLCAmitsurNonemptyPowers
open GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]

def stage : ℕ → Stage A
  | 0 => ⟨B⟩
  | n+1 => ⟨B ⊗[A] (stage n)⟩

/-- Remove the base factor, preserving the left-to-right order. -/
def trim : (n : ℕ) → power A B (n+1) ≃ₐ[A] stage A B n
  | 0 => Algebra.TensorProduct.rid A A B
  | n+1 => Algebra.TensorProduct.congr (AlgEquiv.refl : B ≃ₐ[A] B) (trim n)

theorem trim_zero (b : B) (a : A) :
    trim A B 0 (b ⊗ₜ[A] a) = a • b := rfl

theorem trim_succ (n : ℕ) (b : B) (x : power A B (n+1)) :
    trim A B (n+1) (b ⊗ₜ[A] x) = b ⊗ₜ[A] trim A B n x := rfl

/-- Keeping (B) as the bottom positive stage replaces the terminal
insertion by the usual left inclusion (b ↦ b⊗1). -/
def insertPos : (n i : ℕ) → stage A B n →ₐ[A] stage A B (n+1)
  | _, 0 => Algebra.TensorProduct.includeRight
  | 0, _+1 => Algebra.TensorProduct.includeLeft
  | n+1, i+1 => Algebra.TensorProduct.map (AlgHom.id A B) (insertPos n i)

theorem insertPos_zero (n : ℕ) (x : stage A B n) :
    insertPos A B n 0 x = (1 : B) ⊗ₜ[A] x := by cases n <;> rfl

theorem insertPos_one_stage_zero (i : ℕ) (b : B) :
    insertPos A B 0 (i+1) b = b ⊗ₜ[A] (1 : B) := rfl

theorem insertPos_succ (n i : ℕ) (b : B) (x : stage A B n) :
    insertPos A B (n+1) (i+1) (b ⊗ₜ[A] x) =
      b ⊗ₜ[A] insertPos A B n i x := rfl

/-- The insertion convention agrees with the ordinary overlap/triple
tensor coordinates, in every positive degree. -/
theorem trim_insert (n i : ℕ) :
    (trim A B (n+1)).toAlgHom.comp (insert A B (n+1) i) =
      (insertPos A B n i).comp (trim A B n).toAlgHom := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero =>
      apply DFunLike.ext
      intro x
      change trim A B 1 (insert A B 1 0 x) =
        insertPos A B 0 0 (trim A B 0 x)
      rw [insert_zero_apply, trim_succ, insertPos_zero]
    | succ i =>
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro b a
      change trim A B 1 (insert A B 1 (i+1) (b ⊗ₜ[A] a)) =
        insertPos A B 0 (i+1) (trim A B 0 (b ⊗ₜ[A] a))
      have h : insert A B 0 i a = (1 : B) ⊗ₜ[A] a := by
        cases i <;> rfl
      rw [insert_succ_tmul, trim_succ, h, trim_zero, trim_zero,
        insertPos_one_stage_zero, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  | succ n ih =>
    cases i with
    | zero =>
      apply DFunLike.ext
      intro x
      change trim A B (n+1+1) (insert A B (n+1+1) 0 x) =
        insertPos A B (n+1) 0 (trim A B (n+1) x)
      rw [insert_zero_apply, trim_succ, insertPos_zero]
    | succ i =>
      apply AlgHom.toLinearMap_injective
      apply TensorProduct.ext'
      intro b x
      change trim A B (n+1+1) (insert A B (n+1+1) (i+1) (b ⊗ₜ[A] x)) =
        insertPos A B (n+1) (i+1) (trim A B (n+1) (b ⊗ₜ[A] x))
      rw [insert_succ_tmul, trim_succ, trim_succ, insertPos_succ]
      exact congrArg (fun y => b ⊗ₜ[A] y) (DFunLike.congr_fun (ih i) x)

/-- The two variance-sensitive overlap maps are Mathlib's two inclusions. -/
theorem overlap_faces :
    insertPos A B 0 0 = (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) ∧
    insertPos A B 0 1 = (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) :=
  ⟨rfl, rfl⟩

/-- The three maps into the ordinary triple overlap differ by the inserted
coordinate: front, middle, back, in that order. -/
theorem triple_faces (b c : B) :
    insertPos A B 1 0 (b ⊗ₜ[A] c) = (1 : B) ⊗ₜ[A] (b ⊗ₜ[A] c) ∧
    insertPos A B 1 1 (b ⊗ₜ[A] c) = b ⊗ₜ[A] ((1 : B) ⊗ₜ[A] c) ∧
    insertPos A B 1 2 (b ⊗ₜ[A] c) = b ⊗ₜ[A] (c ⊗ₜ[A] (1 : B)) :=
  ⟨rfl, rfl, rfl⟩

/-- Insertion identities also hold without the trailing base factor. -/
theorem insertPos_comm (n i j : ℕ) (hij : i ≤ j) (hj : j ≤ n+1) :
    (insertPos A B (n+1) (j+1)).comp (insertPos A B n i) =
      (insertPos A B (n+1) i).comp (insertPos A B n j) := by
  apply DFunLike.ext
  intro z
  let x := (trim A B n).symm z
  have hx : trim A B n x = z := (trim A B n).apply_symm_apply z
  have commute (k l : ℕ) (a : power A B (k+1)) :
      trim A B (k+1) (insert A B (k+1) l a) = insertPos A B k l (trim A B k a) :=
    DFunLike.congr_fun (trim_insert A B k l) a
  have eqn := DFunLike.congr_fun (insert_comm A B (n+1) i j hij hj) x
  change insert A B (n+1+1) (j+1) (insert A B (n+1) i x) =
    insert A B (n+1+1) i (insert A B (n+1) j x) at eqn
  have tr := congrArg (trim A B (n+1+1)) eqn
  rw [commute, commute, commute, commute, hx] at tr
  exact tr

end
end GLCAmitsurNonemptyPowers
