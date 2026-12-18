import GLCSpectralTelClosed

/-! # Idempotence of Laurent tensor and vanishing on principal parts -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open TensorProduct Finsupp

section
variable (k V : Type u) [Field k] [AddCommGroup V] [Module k[X] V] [Module (LP k) V]
  [IsScalarTower k[X] (LP k) V]

def idempotent : Change k V ≃ₗ[LP k] V :=
  IsLocalization.moduleLid (Submonoid.powers (Polynomial.X : k[X])) (LP k) V

theorem idempotent_tmul (a : LP k) (v : V) :
    idempotent k V (a ⊗ₜ[k[X]] v) = a • v := rfl
end

variable (k : Type u) [Field k]

theorem kills_parts (x : Change k (Parts k)) : x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | add _ _ hx hy => rw [hx,hy,add_zero]
  | tmul a q =>
    obtain ⟨m,h⟩ := torsion k q
    have e : (Polynomial.X ^ m : k[X]) • (T (-(m:ℤ)) * a) = a := by
      rw [Algebra.smul_def,algebraMap_X_pow,← mul_assoc,← T_add,add_neg_cancel,T_zero,one_mul]
    rw [← e,smul_tmul,h,tmul_zero]

def laurent : Data k (LP k) where
  gr := weight k
  δ := 0
  T := LinearMap.mul k (LP k) (T 1)
  up _ _ _ := Submodule.zero_mem _
  two j x h := by
    change T 1 * x ∈ _
    rw [mul_comm]
    exact weight_mul k h (power_weight k 1)
  sq _ := rfl
  commute _ := (mul_zero _).symm

theorem laurent_action (p : k[X]) (a : LP k) : action (laurent k) p a = p • a := by
  apply multiplication_action
  intro x
  change T 1 * x = (Polynomial.X : k[X]) • x
  rw [Algebra.smul_def,algebraMap_eq_toLaurent,Polynomial.toLaurent_X]

def multiply : Stages (LP k) →ₗ[k] LP k :=
  ((idempotent k (LP k)).toLinearMap.restrictScalars k).comp (evaluate k (LP k))

theorem multiply_single (n : ℕ) (a : LP k) :
    multiply k (single n a) = T (-(n:ℤ)) * a := by
  change idempotent k (LP k) (evaluate k (LP k) _) = _
  rw [eval_single,idempotent_tmul,smul_eq_mul]

theorem multiply_zero (a : LP k) : multiply k (single 0 a) = a := by
  rw [multiply_single,Nat.cast_zero,neg_zero,T_zero,one_mul]

theorem multiply_degree (x : Stages (LP k)) (hx : x ∈ pieces (laurent k) i) :
    multiply k x ∈ weight k i := by
  have e : ∑ n ∈ x.support, single n (x n) = x := sum_single x
  rw [← e,map_sum]
  apply Submodule.sum_mem
  intro n _
  rw [multiply_single]
  have h : x n ∈ weight k (i + 2*n) := hx n
  simpa only [show 2 * -(n:ℤ) + (i+2*n) = i by omega] using
    weight_mul k (power_weight k (-(n:ℤ))) h

end
end GLCSpectral.Koszul.Telescope
