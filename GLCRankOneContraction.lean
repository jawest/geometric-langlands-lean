import GLCFaithfulContraction

/-!
# Contractions in a rank-one chart

On a cyclic module, contraction against a tensor acts by the value of
the pairing on that tensor. Thus the inverse image of 1 under a perfect
pairing contracts to the identity in a free rank-one chart. Combined
with pairing descent, this gives finite projectivity of the specified
base module; it does not yet prove rank at every fiber.
-/

open TensorProduct GLCAffinePairing GLCAffineFiniteProjective GLCFaithfulContraction
set_option warningAsError true

namespace GLCRankOneContraction

noncomputable section
universe u v w z
variable (A : Type u) (M : Type v) (N : Type w)
  [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- A contraction on a cyclic module is scalar multiplication by the pairing value. -/
theorem contract_apply_of_generator (p : M) (hp : ∀ x : M, ∃ a : A, a • p = x)
    (f : M ⊗[A] N →ₗ[A] A) (t : M ⊗[A] N) (x : M) :
    contract A M N f t x = f t • x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, LinearMap.add_apply, add_smul, hs, ht]
  | tmul m n =>
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨b, rfl⟩ := hp m
    rw [contract_tmul]
    simp only [← TensorProduct.smul_tmul', map_smul, smul_eq_mul, smul_smul]
    exact congrArg (fun c : A => c • p) (by ac_rfl)

/-- A free rank-one chart supplies the generator needed for the scalar formula. -/
theorem contract_apply_of_chart (chart : M ≃ₗ[A] A)
    (f : M ⊗[A] N →ₗ[A] A) (t : M ⊗[A] N) (x : M) :
    contract A M N f t x = f t • x := by
  apply contract_apply_of_generator A M N (chart.symm 1)
  intro y
  refine ⟨chart y, chart.injective ?_⟩
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

/-- In a rank-one chart the inverse image of 1 contracts to the identity. -/
theorem contract_inverse_one (chart : M ≃ₗ[A] A) (f : M ⊗[A] N ≃ₗ[A] A) :
    contract A M N f.toLinearMap (f.symm 1) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [contract_apply_of_chart A M N chart]
  change f (f.symm 1) • x = x
  rw [LinearEquiv.apply_symm_apply, one_smul]

variable (B : Type z) [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
local notation "E[" X "]" => (B ⊗[A] X)

/-- A compatible perfect pairing and a rank-one chart after faithfully
flat base change give finite projectivity of the base module. No chart
on the second factor is needed for this contraction argument. -/
theorem finite_projective_of_rankOne_chart
    (chart : E[M] ≃ₗ[B] B) (F : E[M] ⊗[B] E[N] →ₗ[B] B)
    (h : Compatible A B M N F) (hF : Function.Bijective F) :
    Module.Finite A M ∧ Module.Projective A M :=
  finite_projective_of_perfect_pairing A B M N F h hF
    (contract_inverse_one B E[M] E[N] chart (LinearEquiv.ofBijective F hF))

end
end GLCRankOneContraction
