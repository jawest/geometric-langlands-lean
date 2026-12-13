import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Finite projectivity from a coevaluation tensor

Contract a tensor against a pairing to obtain an endomorphism. If the
endomorphism is the identity, a finite presentation of the tensor by
pure tensors gives a retract of a finite free module. No hypothesis of
freeness, rank one, or faithfully flat base change is needed here.
-/

open TensorProduct
open scoped BigOperators
set_option warningAsError true

namespace GLCAffineFiniteProjective

noncomputable section
universe u v w
variable (A : Type u) (M : Type v) (N : Type w)
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- Contract a pure tensor m ⊗ n by sending x to f(x ⊗ n) • m. -/
def contract (f : M ⊗[A] N →ₗ[A] A) :
    M ⊗[A] N →ₗ[A] (M →ₗ[A] M) :=
  TensorProduct.lift
    ((LinearMap.smulRightₗ (R := A) (M := M) (M₂ := M)).flip.compl₂
      (TensorProduct.curry f).flip)

@[simp] theorem contract_tmul (f : M ⊗[A] N →ₗ[A] A) (m : M) (n : N) (x : M) :
    contract A M N f (m ⊗ₜ[A] n) x = f (x ⊗ₜ[A] n) • m := rfl

/-- A tensor is a finite sum of pure tensors, with both factors indexed together. -/
theorem exists_sum_tmul (e : M ⊗[A] N) :
    ∃ k : ℕ, ∃ m : Fin k → M, ∃ n : Fin k → N, e = ∑ i, m i ⊗ₜ[A] n i := by
  induction e using TensorProduct.induction_on with
  | zero => exact ⟨0, Fin.elim0, Fin.elim0, (Fin.sum_univ_zero _).symm⟩
  | tmul m n =>
    refine ⟨1, fun _ => m, fun _ => n, ?_⟩
    rw [Fin.sum_univ_one]
  | add e e' he he' =>
    obtain ⟨k, m, n, rfl⟩ := he
    obtain ⟨l, m', n', rfl⟩ := he'
    refine ⟨k + l, Fin.append m m', Fin.append n n', ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- The contraction factors as a coefficient map and a reconstruction map
through the finite free module indexed by a pure tensor presentation. -/
theorem exists_finite_factorization (f : M ⊗[A] N →ₗ[A] A) (e : M ⊗[A] N) :
    ∃ k : ℕ, ∃ i : M →ₗ[A] (Fin k → A), ∃ s : (Fin k → A) →ₗ[A] M,
      s.comp i = contract A M N f e := by
  obtain ⟨k, m, n, rfl⟩ := exists_sum_tmul A M N e
  let coeff : M →ₗ[A] (Fin k → A) := LinearMap.pi fun j => (TensorProduct.curry f).flip (n j)
  let eval : (Fin k → A) →ₗ[A] M := ∑ j, (LinearMap.proj j).smulRight (m j)
  refine ⟨k, coeff, eval, LinearMap.ext fun x => ?_⟩
  simp only [LinearMap.comp_apply, eval, coeff, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, LinearMap.pi_apply, LinearMap.flip_apply,
    TensorProduct.curry_apply, map_sum, contract_tmul]

/-- A coevaluation tensor satisfying the contraction identity makes M finite projective. -/
theorem finite_projective_of_contract_eq_id (f : M ⊗[A] N →ₗ[A] A) (e : M ⊗[A] N)
    (h : contract A M N f e = LinearMap.id) : Module.Finite A M ∧ Module.Projective A M := by
  obtain ⟨_, i, s, hs⟩ := exists_finite_factorization A M N f e
  rw [h] at hs
  have surj : Function.Surjective s := fun m => ⟨i m, LinearMap.congr_fun hs m⟩
  exact ⟨Module.Finite.of_surjective s surj, Module.Projective.of_split i s hs⟩

end
end GLCAffineFiniteProjective
