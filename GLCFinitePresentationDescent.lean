import GLCFiniteDescent
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Faithfully flat descent of finite presentation

After descending finite generation, take a finite free surjection
onto the module. Flatness identifies the scalar extension of its relation
module with the new kernel. Applying finite generation descent again
gives finite presentation, as in the Stacks Project, Tag 03C4 (2).
-/

open TensorProduct

namespace GLCFiniteDescent
universe u v w z
set_option autoImplicit false
set_option warningAsError true

variable (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
  [Module.FaithfullyFlat A B]

/-- The kernel comparison is B-linear. Hence finite generation of the
relations can be checked after scalar extension, even for a map that
is not surjective. -/
theorem fg_ker_baseChange_iff {N : Type z} {M : Type w}
    [AddCommGroup N] [Module A N] [AddCommGroup M] [Module A M] (f : N →ₗ[A] M) :
    (LinearMap.ker (AlgebraTensorModule.lTensor B B f)).FG ↔ (LinearMap.ker f).FG := by
  rw [← Module.Finite.iff_fg, ← Module.Finite.equiv_iff (LinearMap.tensorKerEquiv B B f),
    finite_baseChange_iff, Module.Finite.iff_fg]

variable (M : Type w) [AddCommGroup M] [Module A M]

/-- Finite presentation descends along faithfully flat maps of commutative rings. -/
theorem finitePresentation_of_baseChange (h : Module.FinitePresentation B (B ⊗[A] M)) :
    Module.FinitePresentation A M := by
  haveI : Module.Finite A M := finite_of_baseChange A B M inferInstance
  obtain ⟨_, f, hf⟩ := Module.Finite.exists_fin' A M
  apply Module.finitePresentation_of_free_of_surjective f hf
  apply (fg_ker_baseChange_iff A B f).mp
  exact Module.FinitePresentation.fg_ker _ (LinearMap.lTensor_surjective B hf)

/-- Finite presentation can be tested on a faithfully flat scalar extension. -/
theorem finitePresentation_baseChange_iff :
    Module.FinitePresentation B (B ⊗[A] M) ↔ Module.FinitePresentation A M :=
  ⟨finitePresentation_of_baseChange A B M, fun _ => inferInstance⟩

end GLCFiniteDescent
