import GLCSpencerTwoTensor
import GLCSpencerResolution

/-! Tensor the actual augmented polynomial and Laurent Spencer sequences with k². -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

open CategoryTheory
variable (k : Type u) [Field k]
variable {R M : Type u} [Ring R] [Algebra k R]
  [AddCommGroup M] [Module k M] [Module R M] [SMulCommClass k R M]
  (D : R) (ev : R →ₗ[R] M)

theorem zero_twice (h : ev D = 0) :
    (twice k ev).comp (twice k (rightD D)) = 0 := by
  apply LinearMap.ext
  intro x
  apply (coords k R M).injective
  funext i
  change coords k R M (twice k ev (twice k (rightD D) x)) i = coords k R M 0 i
  rw [twice_apply,twice_apply,map_zero]
  exact DFunLike.congr_fun (differential_zero D ev h) _

def sequence (h : ev D = 0) :=
  ShortComplex.moduleCatMk (twice k (rightD D)) (twice k ev) (zero_twice k D ev h)

theorem exact_twice (h : ev D = 0)
    (inj : Function.Injective (rightD D))
    (mid : Function.Exact (rightD D) ev)
    (surj : Function.Surjective ev) : (sequence k D ev h).ShortExact where
  mono_f := (ModuleCat.mono_iff_injective _).mpr (by
    intro x y e
    change twice k (rightD D) x = twice k (rightD D) y at e
    apply (coords k R R).injective
    funext i
    apply inj
    rw [← twice_apply,← twice_apply,e])
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr (by
    change Function.Exact (twice k (rightD D)) (twice k ev)
    intro x
    constructor
    · intro hx
      have p (i : Fin 2) : ∃ y, rightD D y = coords k R R x i := by
        apply (mid _).mp
        rw [← twice_apply,hx,map_zero]
        rfl
      choose y hy using p
      refine ⟨(coords k R R).symm y, (coords k R R).injective ?_⟩
      funext i
      rw [twice_apply,LinearEquiv.apply_symm_apply,hy]
    · rintro ⟨y,rfl⟩
      exact DFunLike.congr_fun (zero_twice k D ev h) y)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (by
    intro x
    choose y hy using fun i => surj (coords k R M x i)
    refine ⟨(coords k R R).symm y, (coords k R M).injective ?_⟩
    funext i
    change coords k R M (twice k ev _) i = _
    rw [twice_apply,LinearEquiv.apply_symm_apply,hy])

variable [CharZero k]

theorem polynomial_exact : (sequence k (dP k) (evalP k) (eval_dP k)).ShortExact :=
  exact_twice k _ _ _ (injective_P k) (exact_P k) (onto_P k)

theorem laurent_exact : (sequence k (dL k) (evalL k) (eval_dL k)).ShortExact :=
  exact_twice k _ _ _ (injective_L k) (exact_L k) (onto_L k)

end
end GLCSpencer.Two
