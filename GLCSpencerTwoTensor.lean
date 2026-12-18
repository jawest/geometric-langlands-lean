import Mathlib.LinearAlgebra.TensorProduct.Pi
import GLCSpencerFree

/-! Two-dimensional coefficients. The coordinate equivalence and the tensored maps are linear for the possibly noncommutative operator ring. -/

namespace GLCSpencer.Two
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open TensorProduct
variable (k : Type u) [Field k] (R : Type u) [Ring R]
variable (M : Type u) [AddCommGroup M] [Module k M] [Module R M] [SMulCommClass k R M]

abbrev V := Fin 2 → k
abbrev Twin := M ⊗[k] V k

theorem tmul_read (m : M) (v : V k) :
    piScalarRight k k M (Fin 2) (m ⊗ₜ[k] v) = fun j => v j • m := by
  rw [piScalarRight_apply,piScalarRightHom_tmul]

def coords : Twin k M ≃ₗ[R] (Fin 2 → M) where
  __ := (piScalarRight k k M (Fin 2)).toAddEquiv
  map_smul' r z := by
    change piScalarRight k k M (Fin 2) (r • z) = r • piScalarRight k k M (Fin 2) z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero,map_zero,smul_zero]
    | tmul x y =>
      rw [smul_tmul',tmul_read,tmul_read]
      exact funext fun i => smul_comm (y i) r x
    | add x y a b => rw [smul_add,map_add,map_add,a,b,smul_add]

theorem coords_tmul (m : M) (v : V k) :
    coords k R M (m ⊗ₜ[k] v) = fun j => v j • m := tmul_read k M m v

variable {R M} {N : Type u} [AddCommGroup N] [Module k N] [Module R N] [SMulCommClass k R N]

def twice (f : M →ₗ[R] N) : Twin k M →ₗ[R] Twin k N :=
  (coords k R N).symm.toLinearMap.comp
    ((LinearMap.pi (fun i : Fin 2 => f.comp (LinearMap.proj i))).comp (coords k R M).toLinearMap)

theorem twice_apply (f : M →ₗ[R] N) (x : Twin k M) (i : Fin 2) :
    coords k R N (twice k f x) i = f (coords k R M x i) :=
  congrFun ((coords k R N).apply_symm_apply _) i

theorem twice_tmul [Algebra k R] [IsScalarTower k R M] [IsScalarTower k R N]
    (f : M →ₗ[R] N) (x : M) (v : V k) : twice k f (x ⊗ₜ[k] v) = (f x) ⊗ₜ[k] v := by
  apply (coords k R N).injective
  funext i
  rw [twice_apply,coords_tmul,coords_tmul,f.map_smul_of_tower]

end
end GLCSpencer.Two
