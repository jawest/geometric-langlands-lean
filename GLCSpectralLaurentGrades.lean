import GLCSpectralAugmentedPolynomial
import GLCSpectralFreePolynomial
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Laurent inversion with the cohomological grading, and flatness -/

open CategoryTheory DualNumber
namespace GLCSpectral.Koszul
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {M N : DG k} {i : ℤ}

open scoped Polynomial
open LaurentPolynomial
variable (k : Type u) [Field k]

theorem flat : Module.Flat k[X] (LaurentPolynomial k) :=
  IsLocalization.flat _ (Submonoid.powers (Polynomial.X : k[X]))

def weight (j : ℤ) : Submodule k (LaurentPolynomial k) where
  carrier := {x | x = 0 ∨ ∃ (n : ℤ) (a : k), 2*n=j ∧ x = a • T n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro x y (rfl|⟨n,a,h,rfl⟩) hy
    · rwa [zero_add]
    rcases hy with rfl|⟨m,b,g,rfl⟩
    · exact Or.inr ⟨n,a,h,add_zero _⟩
    obtain rfl : m=n := by omega
    exact Or.inr ⟨m,a+b,g,(add_smul _ _ _).symm⟩
  smul_mem' := by
    rintro a x (rfl|⟨n,b,e,rfl⟩)
    · exact Or.inl (smul_zero _)
    exact Or.inr ⟨n,a*b,e,smul_smul _ _ _⟩

theorem power_weight (n : ℤ) : T n ∈ weight k (2*n) :=
  Or.inr ⟨n,1,rfl,(one_smul k _).symm⟩

theorem weight_mul {j : ℤ} {x y : LaurentPolynomial k}
    (hx : x ∈ weight k i) (hy : y ∈ weight k j) :
    x*y ∈ weight k (i+j) := by
  rcases hx with rfl|⟨n,a,h,rfl⟩
  · exact Or.inl (zero_mul _)
  rcases hy with rfl|⟨m,b,g,rfl⟩
  · exact Or.inl (mul_zero _)
  exact Or.inr ⟨n+m,a*b,by omega,by rw [smul_mul_assoc,mul_smul_comm,smul_smul,T_add]⟩

theorem inverse_degree : (T (-1) : LaurentPolynomial k) ∈ weight k (-2) ∧
    (T 1 : LaurentPolynomial k) * T (-1) = 1 ∧ (T (-1) : LaurentPolynomial k) * T 1 = 1 :=
  ⟨power_weight k (-1), by rw [← T_add, show (1:ℤ)+ -1=0 by decide,T_zero],
    by rw [← T_add, show (-1:ℤ)+1=0 by decide,T_zero]⟩

theorem poly_weight (p : k[X]) (h : ∀ n : ℕ, i ≠ 2*n → p.coeff n = 0) :
    algebraMap k[X] (LaurentPolynomial k) p ∈ weight k i := by
  by_cases z : p = 0
  · rw [z,map_zero]; exact Submodule.zero_mem _
  obtain ⟨n,hn⟩ : ∃ n, i = 2*(n:ℕ) := by
    by_contra! a
    exact z (Polynomial.ext fun n => by rw [h n (a n), Polynomial.coeff_zero])
  have e : p = Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
    apply Polynomial.ext
    intro j
    by_cases a : j=n
    · simp [a]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, a, Ne.symm a, h j (by omega)]
  rw [e, algebraMap_eq_toLaurent, Polynomial.toLaurent_C_mul_X_pow]
  exact Or.inr ⟨n,p.coeff n,hn.symm, (Algebra.smul_def _ _).symm⟩

end
end GLCSpectral.Koszul
