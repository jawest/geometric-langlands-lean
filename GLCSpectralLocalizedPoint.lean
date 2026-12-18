import GLCSpectralLocalizedComplex

/-! # The tensor-extended variable has a degree minus two inverse and nonzero unit -/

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

def inverseT : Module.End (LP k) (UnitTensor k) :=
  (T (-1) : LP k) • (LinearMap.id : Module.End (LP k) (UnitTensor k))

theorem inverse_coord (x : UnitTensor k) :
    unitCoord k (inverseT k x) = T (-1) * unitCoord k x :=
  map_smul (unitCoord k) (T (-1) : LP k) x

theorem inverse_lower (x : UnitTensor k) (hx : x ∈ (localizedPoint k).gr i) :
    inverseT k x ∈ (localizedPoint k).gr (i-2) := by
  change unitCoord k (inverseT k x) ∈ weight k (i-2)
  rw [inverse_coord, show i-2 = -2+i by omega]
  exact weight_mul k (inverse_degree k).1 hx

theorem inverse_both (x : UnitTensor k) :
    tensorT k (inverseT k x) = x ∧ inverseT k (tensorT k x) = x := by
  constructor
  · apply (unitCoord k).injective
    rw [tensorT_apply,inverse_coord,← mul_assoc,(inverse_degree k).2.1,one_mul]
  · apply (unitCoord k).injective
    rw [inverse_coord,tensorT_apply,← mul_assoc,(inverse_degree k).2.2,one_mul]

def power (n : ℤ) : UnitTensor k := (T n : LP k) ⊗ₜ[k[X]] (1 : k[X])

theorem power_coord (n : ℤ) : unitCoord k (power k n) = T n := by
  rw [power,unit_tmul,map_one,one_mul]

theorem power_degree (n : ℤ) : power k n ∈ (localizedPoint k).gr (2*n) := by
  change unitCoord k (power k n) ∈ weight k _
  rw [power_coord]
  exact power_weight k n

theorem power_survives (n : ℤ) :
    ∃ z : Z (localizedPoint k) (2*n), readZ _ z = power k n ∧ cls _ z ≠ 0 := by
  obtain ⟨z,hz⟩ := realize (localizedPoint k) (power_degree k n) rfl
  refine ⟨z,hz,fun e => ?_⟩
  obtain ⟨a,_,ha⟩ := (cls_zero _ z).mp e
  have hu : unitCoord k (power k n) = 0 := by
    rw [← hz,← ha]
    exact map_zero (unitCoord k)
  rw [power_coord] at hu
  exact (isUnit_T (R := k) n).ne_zero hu

theorem inverse_product :
    unitCoord k (power k 1) * unitCoord k (power k (-1)) = 1 := by
  rw [power_coord,power_coord]
  exact (inverse_degree k).2.1

end
end GLCSpectral.Koszul
