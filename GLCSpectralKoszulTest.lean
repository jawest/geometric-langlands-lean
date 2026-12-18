import GLCSpectralLocalizedPoint
import GLCSpectralLocalizedFree
import GLCSpectralCellLocalization

/-! # The two period maps compare on derived classes, and diverge from ordinary inversion on A -/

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
open LaurentPolynomial HomologicalComplex

variable (k : Type u) [Field k]

theorem strip_linear (p : k[X]) (x : Seq (resolved k)) :
    strip k (action (hom (resolved k)) p x) = action (hom (shiftedP k 1)) p (strip k x) := by
  apply intertwine
  intro y
  funext n
  cases n with
  | zero => exact map_zero (sourceStrip k)
  | succ n => rfl

theorem period_classes (j : ℤ) :
    homologyMap (induced (post (periodMap k))) j = homologyMap (induced (periodT k)) j := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨z,rfl⟩ := cls_surjective (hom (resolved k)) j a
  erw [cls_map,cls_map (periodT k),eq_comm,cls_eq,read_map,read_map]
  refine ⟨_,strip_degree k _ (read_degree _ z),?_⟩
  have e := period_homotopy k (readZ _ z)
  have hc : boundary (resolved k) (readZ _ z) = 0 := read_closed _ z
  rw [hc,map_zero,add_zero] at e
  exact eq_sub_iff_add_eq.mp e

theorem variable_tensor (p : k[X]) :
    tensorT k ((1 : LP k) ⊗ₜ[k[X]] p) = (1 : LP k) ⊗ₜ[k[X]] (Polynomial.X*p) :=
  rfl

theorem period_times_inverse :
    unitCoord k (tensorT k ((1 : LP k) ⊗ₜ[k[X]] (1 : k[X]))) *
      unitCoord k (power k (-1)) = 1 := by
  rw [variable_tensor, mul_one, unit_tmul, mul_one, Polynomial.toLaurent_X, power_coord]
  exact (inverse_degree k).2.1

theorem contrast :
    ¬CategoryTheory.Limits.IsZero ((periodSystem k).Q.obj (regular k)) ∧
    (complex (localizedFree k)).Acyclic ∧
    ∃ z : Z (localizedPoint k) 0, readZ _ z = power k 0 ∧ cls _ z ≠ 0 :=
  ⟨regular_not_zero k (periodSystem k).Q,free_vanish k,power_survives k 0⟩

end
end GLCSpectral.Koszul
