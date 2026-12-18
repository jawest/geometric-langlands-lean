import GLCSpectralTelLocal

/-! # Graded idempotence and acyclicity of the closed fiber on L -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open Finsupp
variable (k : Type u) [Field k]

theorem idempotent_grade (x : Change k (LP k)) :
    x ∈ (localized (laurent k) (laurent_action k)).gr i ↔
    idempotent k (LP k) x ∈ weight k i := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact multiply_degree k z hz
  · intro h
    refine ⟨single 0 (idempotent k (LP k) x),piece_single _ _ ?_,?_⟩
    · simpa using h
    · exact (idempotent k (LP k)).injective (multiply_zero k _)

theorem multiply_gap (x : Stages (LP k)) : multiply k (gap (laurent k) x) = 0 := by
  change idempotent k (LP k) (evaluate k (LP k) _) = _
  rw [eval_gap (laurent k) (laurent_action k),map_zero]

theorem local_boundary (x : (Stages (LP k) × Stages (LP k)) × LP k)
    (hx : x ∈ (closed (laurent k)).gr i) (hc : (closed (laurent k)).δ x = 0) :
    ∃ y ∈ (closed (laurent k)).gr (i-1), (closed (laurent k)).δ y = x := by
  obtain ⟨⟨y,x⟩,b⟩ := x
  rw [closed_d _ (fun _ => rfl)] at hc
  have e : -(gap (laurent k) x + single 0 b) = 0 := congrArg (fun p => p.1.1) hc
  rw [neg_eq_zero] at e
  have hb := congrArg (multiply k) e
  rw [map_add,multiply_gap,zero_add,multiply_zero,map_zero] at hb
  subst b
  rw [single_zero,add_zero] at e
  obtain rfl : x = 0 := gap_injective _ (e.trans (map_zero _).symm)
  have hy := ((closed_grade _ _ _ _).mp hx).1.1
  have hm := multiply_degree k y hy
  have h0 : multiply k (y - single 0 (multiply k y)) = 0 := by
    rw [map_sub,multiply_zero,sub_self]
  obtain ⟨z,hz⟩ := eval_exact (laurent k) (laurent_action k) _
    ((idempotent k (LP k)).injective (h0.trans (map_zero _).symm))
  have hzm : z ∈ pieces (laurent k) (i-1) := by
    apply gap_reflect
    rw [hz]
    exact Submodule.sub_mem _ hy (piece_single _ _ (by simpa using hm))
  refine ⟨((0,-z),-multiply k y),(closed_grade _ _ _ _).mpr
    ⟨⟨Submodule.zero_mem _,Submodule.neg_mem _ hzm⟩,Submodule.neg_mem _ hm⟩,?_⟩
  rw [closed_d _ (fun _ => rfl),map_neg,hz,single_neg,← neg_add,neg_neg,sub_add_cancel]

theorem local_vanishing (j : ℤ) (a : H (closed (laurent k)) j) : a = 0 := by
  obtain ⟨z,rfl⟩ := cls_surjective _ j a
  exact (cls_zero _ _).mpr (local_boundary k _ (read_degree _ z) (read_closed _ z))

end
end GLCSpectral.Koszul.Telescope
