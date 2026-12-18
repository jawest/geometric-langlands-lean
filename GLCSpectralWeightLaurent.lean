import GLCSpectralWeights
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-! # The Laurent coalgebra and coefficient slices of actual tensors -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}
open scoped TensorProduct DirectSum
open LaurentPolynomial
variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

abbrev L (k : Type u) [Field k] := LaurentPolynomial k

theorem delta_T (k : Type u) [Field k] (n : ℤ) :
    Coalgebra.comul (T n : L k) = (T n : L k) ⊗ₜ[k] T n := by
  simpa only [map_one,one_mul] using comul_C_mul_T_self (1 : k) n

theorem counit_T (k : Type u) [Field k] (n : ℤ) :
    Coalgebra.counit (T n : L k) = (1 : k) := by
  simpa only [map_one,one_mul] using counit_C_mul_T (R := k) (1 : k) n

def coords (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] L k ≃ₗ[k] ℤ →₀ V :=
  TensorProduct.finsuppScalarRight k V ℤ

def extract (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (d : ℤ) :
    V ⊗[k] L k →ₗ[k] V :=
  (Finsupp.lapply d).comp (coords k V).toLinearMap

theorem extract_T (d i : ℤ) (x : V) :
    extract k V d (x ⊗ₜ[k] T i) = if i = d then x else 0 := by
  change TensorProduct.finsuppScalarRight k V ℤ (x ⊗ₜ[k] Finsupp.single i 1) d = _
  rw [TensorProduct.finsuppScalarRight_apply_tmul_apply,Finsupp.single_apply]
  split <;> simp

theorem tensor_expansion (y : V ⊗[k] L k) :
    ∑ i ∈ (coords k V y).support, (extract k V i y ⊗ₜ[k] T i) = y := by
  apply (coords k V).injective
  rw [map_sum]
  have e (i : ℤ) (x : V) :
      coords k V (x ⊗ₜ[k] T i) = Finsupp.single i x := by
    apply Finsupp.ext
    intro d
    rw [Finsupp.single_apply]
    exact extract_T (k := k) d i x
  simp_rw [e]
  exact Finsupp.sum_single (coords k V y)

theorem tensor_ind {P : V ⊗[k] L k → Prop} (y : V ⊗[k] L k)
    (z : P 0) (a : ∀ x y, P x → P y → P (x+y)) (t : ∀ x i, P (x ⊗ₜ[k] T i)) : P y := by
  rw [← tensor_expansion y]
  exact Finset.sum_induction _ P a z (fun i _ => t _ _)

def fold (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] L k →ₗ[k] V :=
  (TensorProduct.rid k V).toLinearMap.comp (Coalgebra.counit.lTensor V)

theorem fold_T (x : V) (d : ℤ) :
    fold k V (x ⊗ₜ[k] T d) = x := by
  simp only [fold,LinearMap.comp_apply,LinearMap.lTensor_tmul,counit_T,
    LinearEquiv.coe_coe,TensorProduct.rid_tmul,one_smul]

def duplicate (k V : Type u) [Field k] [AddCommGroup V] [Module k V] :
    V ⊗[k] L k →ₗ[k] (V ⊗[k] L k) ⊗[k] L k :=
  (TensorProduct.assoc k V (L k) (L k)).symm.toLinearMap.comp
    (Coalgebra.comul.lTensor V)

theorem duplicate_T (x : V) (d : ℤ) :
    duplicate k V (x ⊗ₜ[k] T d) = (x ⊗ₜ[k] T d) ⊗ₜ[k] T d := by
  simp only [duplicate,LinearMap.comp_apply,LinearMap.lTensor_tmul,delta_T,
    LinearEquiv.coe_coe,TensorProduct.assoc_symm_tmul]

theorem extract_dup (y : V ⊗[k] L k) (i : ℤ) :
    extract k _ i (duplicate k V y) = extract k V i y ⊗ₜ[k] T i := by
  induction y using tensor_ind with
  | z => simp
  | a _ _ p q => rw [map_add,map_add,p,q,map_add,TensorProduct.add_tmul]
  | t x d =>
    rw [duplicate_T,extract_T,extract_T]
    split
    · subst d; rfl
    · simp

theorem extract_map (f : V →ₗ[k] W) (y : V ⊗[k] L k) (i : ℤ) :
    extract k W i (f.rTensor (L k) y) = f (extract k V i y) := by
  induction y using tensor_ind with
  | z => simp
  | a _ _ p q => rw [map_add,map_add,p,q,map_add,map_add]
  | t x d =>
    rw [LinearMap.rTensor_tmul,extract_T,extract_T]
    split <;> simp

end
end GLCSpectral.Weight
