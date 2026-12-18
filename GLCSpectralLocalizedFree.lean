import GLCSpectralLocalizedComplex

/-! # A signed degree minus one Laurent contraction for the free target -/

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

def lower : Module.End (LP k) (FreeTensor k) where
  toFun x := (freeCoord k).symm (-(T (-1)*(freeCoord k x).2),0)
  map_add' x y := by rw [← map_add, map_add]; simp [mul_add,add_comm]
  map_smul' a x := by
    rw [RingHom.id_apply, ← map_smul, map_smul]
    simp [mul_left_comm]

theorem lower_coord (x : FreeTensor k) :
    freeCoord k (lower k x) = (-(T (-1)*(freeCoord k x).2),0) :=
  (freeCoord k).apply_symm_apply _

theorem lower_degree (x : FreeTensor k) (hx : x ∈ (localizedFree k).gr i) :
    lower k x ∈ (localizedFree k).gr (i-1) := by
  change freeCoord k (lower k x) ∈ (weight k (i-1)).prod (weight k (i-1+1))
  rw [lower_coord]
  refine ⟨Submodule.neg_mem _ ?_,Submodule.zero_mem _⟩
  rw [show i-1 = -2+(i+1) by omega]
  exact weight_mul k (inverse_degree k).1 hx.2

theorem contract_tensor (x : FreeTensor k) :
    tensorD k (lower k x) + lower k (tensorD k x) = x := by
  apply (freeCoord k).injective
  rw [map_add,tensorD_apply,lower_coord,lower_coord,tensorD_apply]
  simp [pairD, ← mul_assoc, (inverse_degree k).2.1, (inverse_degree k).2.2]

theorem free_vanish : (complex (localizedFree k)).Acyclic := by
  intro j
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hz (x : H (localizedFree k) j) : x = 0 := by
    obtain ⟨z,rfl⟩ := cls_surjective (localizedFree k) j x
    rw [cls_zero]
    refine ⟨_,lower_degree k _ (read_degree _ z),?_⟩
    have h : tensorD k (readZ (localizedFree k) z) = 0 := read_closed _ z
    have e := contract_tensor k (readZ _ z)
    rw [h,map_zero,add_zero] at e
    exact e
  haveI : Subsingleton (H (localizedFree k) j) := ⟨fun a b => (hz a).trans (hz b).symm⟩
  exact ModuleCat.isZero_of_subsingleton _

end
end GLCSpectral.Koszul
