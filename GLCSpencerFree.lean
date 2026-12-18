import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms

/-! The augmented two-term left free complex and its quotient map. -/

namespace GLCSpencer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open CategoryTheory
variable {R M : Type u} [Ring R] [AddCommGroup M] [Module R M]
    (D : R) (ev : R →ₗ[R] M)

abbrev rightD := LinearMap.mulRight R D

theorem differential_zero (h : ev D = 0) : ev.comp (rightD D) = 0 := by
  apply LinearMap.ext
  intro x
  change ev (x • D) = 0
  rw [map_smul,h,smul_zero]

def augmented (h : ev D = 0) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.moduleCatMk (rightD D) ev (differential_zero D ev h)

theorem exact_of_division (h : ev D = 0)
    (div : ∀ F, ev F = 0 → ∃ G, G * D = F) :
    Function.Exact (rightD D) ev := by
  intro F
  refine ⟨div F, ?_⟩
  rintro ⟨G,rfl⟩
  exact DFunLike.congr_fun (differential_zero D ev h) G

theorem free_resolution (h : ev D = 0)
    (inj : Function.Injective (rightD D))
    (mid : Function.Exact (rightD D) ev)
    (surj : Function.Surjective ev) : (augmented D ev h).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr inj
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr mid
  epi_g := (ModuleCat.epi_iff_surjective _).mpr surj

def quotient (mid : Function.Exact (rightD D) ev) (surj : Function.Surjective ev) :
    (R ⧸ LinearMap.range (rightD D)) ≃ₗ[R] M :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp mid).symm).trans
    (ev.quotKerEquivOfSurjective surj)

theorem quotient_apply (mid : Function.Exact (rightD D) ev) (surj : Function.Surjective ev)
    (F : R) : quotient D ev mid surj (Submodule.Quotient.mk F) = ev F := rfl

end
end GLCSpencer
