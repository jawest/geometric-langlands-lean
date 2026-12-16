import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Faithfully flat descent of finite generation

A finite family of tensors uses only a finitely generated submodule of
the original module. The range after extension is a B-submodule, so it
contains the entire B-span of that family. See Stacks Project, Tag 03C4 (1).
-/

open TensorProduct

namespace GLCFiniteDescent
universe u v w
set_option autoImplicit false
set_option warningAsError true

variable (A : Type u) (B : Type v) (M : Type w)
  [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup M] [Module A M]

/-- A finitely generated submodule downstairs suffices to lift the B-span
of a finite set upstairs. This step requires no flatness. -/
theorem exists_fg_span_le_range (s : Set (B ⊗[A] M)) (hs : s.Finite) :
    ∃ J : Submodule A M, J.FG ∧
      Submodule.span B s ≤ LinearMap.range (AlgebraTensorModule.lTensor B B J.subtype) := by
  obtain ⟨J, hJ, h⟩ := Submodule.exists_fg_le_subset_range_rTensor_subtype
    (TensorProduct.comm A B M '' s) (hs.image _)
  refine ⟨J, hJ, Submodule.span_le.mpr ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := h (Set.mem_image_of_mem _ hx)
  refine ⟨(TensorProduct.comm A B J).symm y, ?_⟩
  change J.subtype.lTensor B ((TensorProduct.comm A B J).symm y) = x
  rw [← LinearMap.comm_comp_rTensor_comp_comm_eq]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hy]
  exact (TensorProduct.comm A B M).symm_apply_apply x

/-- Finite generation descends along a faithfully flat ring map. -/
theorem finite_of_baseChange [Module.FaithfullyFlat A B] (h : Module.Finite B (B ⊗[A] M)) :
    Module.Finite A M := by
  obtain ⟨s, hs⟩ := h.fg_top
  obtain ⟨J, hJ, hr⟩ := exists_fg_span_le_range A B M s s.finite_toSet
  rw [hs, top_le_iff, LinearMap.range_eq_top] at hr
  have surj := (Module.FaithfullyFlat.lTensor_surjective_iff_surjective A B J.subtype).mp hr
  rw [← LinearMap.range_eq_top, Submodule.range_subtype] at surj
  exact ⟨surj ▸ hJ⟩

/-- Finiteness can be tested on a faithfully flat scalar extension. -/
theorem finite_baseChange_iff [Module.FaithfullyFlat A B] :
    Module.Finite B (B ⊗[A] M) ↔ Module.Finite A M :=
  ⟨finite_of_baseChange A B M, fun _ => inferInstance⟩

end GLCFiniteDescent
