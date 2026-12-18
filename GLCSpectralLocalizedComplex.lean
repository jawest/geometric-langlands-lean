import GLCSpectralLaurentTensor

/-! # Cohomological gradings and differentials on the two tensor products -/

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

open scoped Polynomial TensorProduct
open LaurentPolynomial TensorProduct
variable (k : Type u) [Field k]

scoped instance unitScalars : Module k (UnitTensor k) :=
  Module.compHom (UnitTensor k) (algebraMap k (LP k))

scoped instance freeScalars : Module k (FreeTensor k) :=
  Module.compHom (FreeTensor k) (algebraMap k (LP k))

scoped instance unitTower : IsScalarTower k (LP k) (UnitTensor k) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

scoped instance freeTower : IsScalarTower k (LP k) (FreeTensor k) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

def localizedPoint : Data k (UnitTensor k) where
  gr j := (weight k j).comap ((unitCoord k).toLinearMap.restrictScalars k)
  δ := 0
  T := (tensorT k).restrictScalars k
  up _ _ _ := Submodule.zero_mem _
  two j x h := by
    change unitCoord k (tensorT k x) ∈ weight k (j+2)
    rw [tensorT_apply,mul_comm]
    exact weight_mul k h (power_weight k 1)
  sq _ := rfl
  commute x := (map_zero (tensorT k)).symm

def localizedFree : Data k (FreeTensor k) where
  gr j := ((weight k j).prod (weight k (j+1))).comap
    ((freeCoord k).toLinearMap.restrictScalars k)
  δ := (tensorD k).restrictScalars k
  T := ((T 1 : LP k) • (LinearMap.id : Module.End (LP k) (FreeTensor k))).restrictScalars k
  up j x h := by
    change freeCoord k (tensorD k x) ∈ (weight k (j+1)).prod (weight k (j+1+1))
    rw [tensorD_apply]
    refine ⟨Submodule.zero_mem _, Submodule.neg_mem _ ?_⟩
    change T 1 * (freeCoord k x).1 ∈ weight k (j+1+1)
    rw [mul_comm, show j+1+1=j+2 by omega]
    exact weight_mul k h.1 (power_weight k 1)
  two j x h := by
    change freeCoord k ((T 1 : LP k) • x) ∈ (weight k (j+2)).prod (weight k (j+2+1))
    rw [map_smul, show j+2+1=j+1+2 by omega]
    change T 1 * (freeCoord k x).1 ∈ weight k (j+2) ∧
      T 1 * (freeCoord k x).2 ∈ weight k (j+1+2)
    rw [mul_comm, mul_comm (T 1)]
    exact ⟨weight_mul k h.1 (power_weight k 1),weight_mul k h.2 (power_weight k 1)⟩
  sq x := by
    apply (freeCoord k).injective
    change freeCoord k (tensorD k (tensorD k x)) = _
    rw [tensorD_apply, tensorD_apply,map_zero]
    simp [pairD]
  commute x := map_smul (tensorD k) (T 1) x

end
end GLCSpectral.Koszul
