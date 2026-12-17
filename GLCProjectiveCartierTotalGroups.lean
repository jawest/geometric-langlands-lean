import GLCProjectiveCartierTotalZero

/-! Exactness at the middle and residue in degree two for the ordinary pushed total. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open scoped Cech
open Equalizer

theorem surjective : Function.Surjective (δ (sheaf k 0)) := by
  intro x
  obtain ⟨y, h⟩ := DeRham.functions_surjective k (overlapIso k 0 x)
  refine ⟨(pairIso k 0).symm y, (overlapIso k 0).injective ?_⟩
  rw [compare, LinearEquiv.apply_symm_apply, h]

theorem injective : Function.Injective (δ (sheaf k (-2))) := by
  intro x y h
  apply (pairIso k (-2)).injective
  apply DeRham.forms_injective k
  rw [← compare, ← compare, h]

variable {k} {M N : (model k).Modules} {d : M ⟶ N}
variable (t : Retraction (sheaf k 0) (sheaf k (-2)) d)

include t in
theorem exact_middle : (total d).Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  change d₁ d x = 0 at hx
  have he := t.contract₁ x
  rw [hx, map_zero, add_zero] at he
  have hz : faces t.s x.2 = 0 := by
    apply injective k
    rw [square, map_zero, (sub_eq_zero.mp hx : δ N x.2 = edge d x.1),
      edge_comp, t.ds_zero]
    rfl
  obtain ⟨a, ha⟩ := surjective k (edge t.r x.1)
  refine ⟨t.h₁ x + faces t.i a, ?_⟩
  change d₀ d _ = x
  rw [map_add]
  refine Eq.trans (congrArg (fun y => d₀ d (t.h₁ x) + y) ?_) he
  change (δ M (faces t.i a), faces d (faces t.i a)) =
    (edge t.i (edge t.r x.1), faces t.j (faces t.s x.2))
  rw [square, ha, faces_comp, t.id_zero, hz, map_zero]
  rfl

def residue : C₁ k N →ₗ[k] k :=
  (DeRham.residue k).comp ((overlapIso k (-2)).toLinearMap.comp (edge t.s))

theorem range_residue : LinearMap.range (d₁ d) = LinearMap.ker (residue t) := by
  have hr := (DeRham.range_dOne k).symm.trans (DeRham.range_residue k)
  ext x
  change _ ↔ overlapIso k (-2) (edge t.s x) ∈ LinearMap.ker (DeRham.residue k)
  rw [← hr]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨pairIso k (-2) (faces t.s y.2), ?_⟩
    rw [← compare, square, d₁_apply, map_sub, edge_comp, t.ds_zero,
      show edge (0 : M ⟶ sheaf k (-2)) y.1 = 0 from rfl, sub_zero]
  · rintro ⟨y, hy⟩
    let z := (pairIso k (-2)).symm y
    have hz : δ (sheaf k (-2)) z = edge t.s x := by
      apply (overlapIso k (-2)).injective
      rw [compare, show pairIso k (-2) z = y from LinearEquiv.apply_symm_apply _ _, hy]
    refine ⟨t.h₂ x + (0, faces t.j z), ?_⟩
    rw [map_add, d₁_apply d (0, _)]
    change d₁ d (t.h₂ x) + (δ N (faces t.j z) - edge d 0) = x
    rw [map_zero, sub_zero, square, hz, t.contract₂]

def generator : C₁ k N := edge t.j ((overlapIso k (-2)).symm (DeRham.dlog k))

theorem normalized : residue t (generator t) = 1 := by
  let x := (overlapIso k (-2)).symm (DeRham.dlog k)
  change DeRham.residue k (overlapIso k (-2) (edge t.s (edge t.j x))) = 1
  rw [edge_comp, t.js, show edge (𝟙 _) x = x from rfl,
    show overlapIso k (-2) x = _ from (overlapIso k (-2)).apply_symm_apply _, DeRham.residue_dlog]

def degreeTwo : (C₁ k N ⧸ LinearMap.range (d₁ d)) ≃ₗ[k] k :=
  (Submodule.quotEquivOfEq _ _ (range_residue t)).trans
    ((residue t).quotKerEquivOfSurjective (by
      intro a
      exact ⟨a • generator t, by rw [map_smul, normalized, smul_eq_mul, mul_one]⟩))

theorem degreeTwo_generator :
    degreeTwo t (Submodule.Quotient.mk (generator t)) = 1 := normalized t

end
end GLC1.ProjectiveLine.Cartier.Pushed
