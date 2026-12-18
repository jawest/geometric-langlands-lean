import GLCSpectralLaurentGrades

/-! # Flat extension of the two polynomial presentations by the actual tensor product -/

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

abbrev LP := LaurentPolynomial k
abbrev UnitTensor := LP k ⊗[k[X]] k[X]
abbrev FreeTensor := LP k ⊗[k[X]] (k[X] × k[X])

def unitCoord : UnitTensor k ≃ₗ[LP k] LP k :=
  AlgebraTensorModule.rid k[X] (LP k) (LP k)

def freeCoord : FreeTensor k ≃ₗ[LP k] LP k × LP k :=
  (prodRight k[X] (LP k) (LP k) k[X] k[X]).trans ((unitCoord k).prodCongr (unitCoord k))

theorem unit_tmul (a : LP k) (p : k[X]) :
    unitCoord k (a ⊗ₜ[k[X]] p) = Polynomial.toLaurent p * a := by
  change p • a = _
  rw [Algebra.smul_def]
  rfl

theorem free_tmul (a : LP k) (p : k[X] × k[X]) :
    freeCoord k (a ⊗ₜ[k[X]] p) =
      (Polynomial.toLaurent p.1 * a,Polynomial.toLaurent p.2 * a) :=
  Prod.ext (unit_tmul k a p.1) (unit_tmul k a p.2)

def tensorT : Module.End (LP k) (UnitTensor k) :=
  AlgebraTensorModule.lTensor (LP k) (LP k)
    (LinearMap.mul k[X] k[X] Polynomial.X)

def tensorD : Module.End (LP k) (FreeTensor k) :=
  AlgebraTensorModule.lTensor (LP k) (LP k) (pairD k[X] Polynomial.X)

theorem tensorT_apply (x : UnitTensor k) : unitCoord k (tensorT k x) = T 1 * unitCoord k x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h g => rw [map_add,map_add,map_add,h,g,mul_add]
  | tmul a p =>
    rw [tensorT, AlgebraTensorModule.lTensor_tmul, show LinearMap.mul k[X] k[X] Polynomial.X p = Polynomial.X * p from rfl]
    rw [unit_tmul, unit_tmul, map_mul, Polynomial.toLaurent_X, mul_assoc]

theorem tensorD_apply (x : FreeTensor k) :
    freeCoord k (tensorD k x) = pairD (LP k) (T 1) (freeCoord k x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y h g => rw [map_add,map_add,map_add,h,g,map_add]
  | tmul a p =>
    change freeCoord k (a ⊗ₜ[k[X]] ((0,-(Polynomial.X*p.1)) : k[X] × k[X])) = _
    rw [free_tmul, free_tmul]
    simp [pairD, mul_assoc]

theorem tmul_weight {j : ℤ} {a : LP k} (ha : a ∈ weight k i) (p : k[X])
    (hp : p ∈ (model (augModel k)).gr j) :
    unitCoord k (a ⊗ₜ[k[X]] p) ∈ weight k (i+j) := by
  rw [unit_tmul, mul_comm]
  exact weight_mul k ha (poly_weight k p ((point_degree k _).mp hp))

theorem free_tmul_weight {j : ℤ} {a : LP k} (ha : a ∈ weight k i) (p : k[X] × k[X])
    (hp : p ∈ (model (freeModel k)).gr j) :
    freeCoord k (a ⊗ₜ[k[X]] p) ∈ (weight k (i+j)).prod (weight k (i+j+1)) := by
  have h := (free_gr k p).mp hp
  rw [free_tmul, mul_comm, mul_comm _ a, add_assoc]
  exact ⟨weight_mul k ha (poly_weight k p.1 (fun n => (h n).1)),
    weight_mul k ha (poly_weight k p.2 (fun n e => (h n).2 (by omega)))⟩

end
end GLCSpectral.Koszul
