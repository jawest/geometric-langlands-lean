import GLCAmitsurEffaceTotal
import GLCAmitsurNormalizedCoassoc
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! A faithfully flat coefficient enlargement and its actual cokernel.
Exactness is checked before taking products over words. -/
open CategoryTheory Simplicial
namespace GLCAmitsurEfface
open GLCAmitsurWord GLCAmitsurWord.Word
open GLCAmitsurCohomologyRows GLCAmitsurBarTwo GLCAmitsurNaturalityTriple
  GLCAmitsurBarRetract GLCAmitsurBarPrism GLCAmitsurBarLinear
  GLCAmitsurBarVertical GLCAmitsurBarScalar
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
variable {i j k l : SimplexCategory}
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {X Y Z U : Complex A}

open GLCAmitsurCofaceAlgebra GLCAmitsurNormalizedCoassoc CategoryTheory.Limits
open scoped TensorProduct
variable (B) (Y)

abbrev smaller := cokernel (inc B Y)
abbrev modOut : big B Y ⟶ smaller B Y := cokernel.π (inc B Y)

theorem surj (n : ℕ) : Function.Surjective ((modOut B Y).f n).hom := by
  apply (ModuleCat.epi_iff_surjective _).mp
  exact (HomologicalComplex.eval _ _ n).map_epi (modOut B Y)

theorem seq_exact (n : ℕ) :
    Function.Exact ((inc B Y).f n).hom ((modOut B Y).f n).hom := by
  let S := ShortComplex.mk (inc B Y) (modOut B Y) (cokernel.condition _)
  have h : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel _)
  rw [LinearMap.exact_iff]
  exact (h.map (HomologicalComplex.eval _ _ n)).moduleCat_range_eq_ker.symm

variable [Module.FaithfullyFlat A B]
theorem inj (n : ℕ) : Function.Injective ((inc B Y).f n).hom := by
  letI : Module.FaithfullyFlat A (power A B 1) :=
    Module.FaithfullyFlat.of_linearEquiv A B (vertexRing A B).symm.toLinearEquiv
  intro x y h
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff A (Y.X n) (A := power A B 1) _).mp
  change ((inc B Y).f n).hom (x-y) = 0
  rw [map_sub,h,sub_self]

theorem pow_flat (n : ℕ) : Module.Flat A (power A B n) := by
  induction n with
  | zero => exact inferInstanceAs (Module.Flat A A)
  | succ n ih =>
    exact inferInstanceAs (Module.Flat A (B ⊗[A] (power A B n)))

theorem tensor_inj (i : SimplexCategory) (n : ℕ) :
    Function.Injective ((tensorMap B (inc B Y) i).f n).hom := by
  letI := pow_flat (A := A) B (i.len+1)
  exact Module.Flat.lTensor_preserves_injective_linearMap
    (M := power A B (i.len+1)) _ (inj B Y n)

theorem tensor_exact (i : SimplexCategory) (n : ℕ) :
    Function.Exact ((tensorMap B (inc B Y) i).f n).hom
      ((tensorMap B (modOut B Y) i).f n).hom := by
  letI := pow_flat (A := A) B (i.len+1)
  exact Module.Flat.lTensor_exact (power A B (i.len+1)) (seq_exact B Y n)

omit [Module.FaithfullyFlat A B] in
theorem tensor_surj (i : SimplexCategory) (n : ℕ) :
    Function.Surjective ((tensorMap B (modOut B Y) i).f n).hom :=
  LinearMap.lTensor_surjective (power A B (i.len+1)) (surj B Y n)

end
end GLCAmitsurEfface
