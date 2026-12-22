import GLCAmitsurCofaceAlgebra

/-! Compare the recursive module differential to its separately indexed, signed cofaces. -/
open TensorProduct
open scoped TensorProduct BigOperators
namespace GLCAmitsurSignedFaces
open GLCAmitsurAllDegrees GLCAmitsurCofaceAlgebra
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (M : ModuleCat.{u} A)
local notation "T" => term A B M

def moduleInsert : (n i : ℕ) → T n →ₗ[A] T (n+1)
  | n, 0 => GLCAmitsurModule.unit A B (T n)
  | 0, _+1 => GLCAmitsurModule.unit A B M
  | n+1, i+1 => (moduleInsert n i).lTensor B

theorem moduleInsert_zero (n : ℕ) (x : T n) :
    moduleInsert A B M n 0 x = (1 : B) ⊗ₜ[A] x := by
  cases n <;> rfl

theorem moduleInsert_succ (n i : ℕ) (b : B) (x : T n) :
    moduleInsert A B M (n+1) (i+1) (b ⊗ₜ[A] x) =
      b ⊗ₜ[A] moduleInsert A B M n i x := rfl

def alternating (n : ℕ) : T n →ₗ[A] T (n+1) :=
  ∑ i : Fin (n+1), (-1 : A)^i.val • moduleInsert A B M n i.val

theorem alternating_eq_δ (n : ℕ) : alternating A B M n = δ A B M n := by
  induction n with
  | zero =>
    simp [alternating]
    rfl
  | succ n ih =>
    apply TensorProduct.ext'
    intro b x
    change alternating A B M (n+1) (b ⊗ₜ[A] x) = δ A B M (n+1) (b ⊗ₜ[A] x)
    rw [δ_succ, ← ih]
    rw [alternating, Fin.sum_univ_succ, alternating]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Fin.val_zero, pow_zero, one_smul, Fin.val_succ, moduleInsert_zero, moduleInsert_succ]
    rw [TensorProduct.tmul_sum, sub_eq_add_neg]
    apply congrArg ((1 : B) ⊗ₜ[A] (b ⊗ₜ[A] x) + ·)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ', neg_one_mul, neg_smul, TensorProduct.tmul_smul]

/-- Identify the module iterates with scalar extension at each algebra stage. -/
def coefficientTensor : (n : ℕ) → power A B n ⊗[A] M ≃ₗ[A] T n
  | 0 => TensorProduct.lid A M
  | n+1 => (TensorProduct.assoc A B (power A B n) M).trans
      (TensorProduct.congr (LinearEquiv.refl A B) (coefficientTensor n))

theorem coefficientTensor_succ (n : ℕ) (b : B) (p : power A B n) (m : M) :
    coefficientTensor A B M (n+1) ((b ⊗ₜ[A] p) ⊗ₜ[A] m) =
      b ⊗ₜ[A] coefficientTensor A B M n (p ⊗ₜ[A] m) := rfl

/-- The module face is extension along the actual algebra insertion on
coefficients, transported along the iterated tensor comparison. -/
theorem coefficientTensor_insert (n i : ℕ) :
    (coefficientTensor A B M (n+1)).toLinearMap.comp
      ((insert A B n i).toLinearMap.rTensor M) =
        (moduleInsert A B M n i).comp (coefficientTensor A B M n).toLinearMap := by
  induction n generalizing i with
  | zero =>
    cases i <;> apply TensorProduct.ext' <;> intro p m <;> rfl
  | succ n ih =>
    cases i with
    | zero =>
      apply TensorProduct.ext'
      intro p m
      change coefficientTensor A B M (n+1+1) ((insert A B (n+1) 0 p) ⊗ₜ[A] m) =
        moduleInsert A B M (n+1) 0 (coefficientTensor A B M (n+1) (p ⊗ₜ[A] m))
      rw [insert_zero_apply, coefficientTensor_succ, moduleInsert_zero]
    | succ i =>
      apply TensorProduct.ext'
      intro p m
      induction p using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul b p =>
        change coefficientTensor A B M (n+1+1)
          ((insert A B (n+1) (i+1) (b ⊗ₜ[A] p)) ⊗ₜ[A] m) =
            moduleInsert A B M (n+1) (i+1)
              (coefficientTensor A B M (n+1) ((b ⊗ₜ[A] p) ⊗ₜ[A] m))
        rw [insert_succ_tmul, coefficientTensor_succ, coefficientTensor_succ, moduleInsert_succ]
        exact congrArg (fun y => b ⊗ₜ[A] y)
          (LinearMap.congr_fun (ih i) (p ⊗ₜ[A] m))

/-- The alternating sum of the actual algebra cofaces, tensored with M. -/
def algebraAlternating (n : ℕ) : power A B n ⊗[A] M →ₗ[A] power A B (n+1) ⊗[A] M :=
  ∑ i : Fin (n+1), (-1 : A)^i.val • ((face A B n i).toLinearMap.rTensor M)

/-- The existing augmented Amitsur differential is this actual signed sum
after the canonical tensor comparison, for every coefficient module. -/
theorem coefficientTensor_alternating (n : ℕ) :
    (coefficientTensor A B M (n+1)).toLinearMap.comp (algebraAlternating A B M n) =
      (δ A B M n).comp (coefficientTensor A B M n).toLinearMap := by
  apply LinearMap.ext
  intro z
  change coefficientTensor A B M (n+1) (algebraAlternating A B M n z) =
    δ A B M n (coefficientTensor A B M n z)
  rw [← alternating_eq_δ]
  simp only [algebraAlternating, alternating, LinearMap.sum_apply, LinearMap.smul_apply,
    map_sum, map_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrArg ((-1 : A)^i.val • ·)
    (LinearMap.congr_fun (coefficientTensor_insert A B M n i.val) z)

end
end GLCAmitsurSignedFaces
