import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! The first connecting map and dimension shifting for a short exact sequence. No injective hypothesis is needed here. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open Abelian
universe v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (P : C) {S : ShortComplex C} (h : S.ShortExact)

def boundary : (P ⟶ S.X₃) →+ Ext.{w} P S.X₁ 1 :=
  (h.extClass.postcomp P (zero_add 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

theorem boundary_zero (f : P ⟶ S.X₃) :
    boundary P h f = 0 ↔ ∃ g : P ⟶ S.X₂, g ≫ S.g = f := by
  change (Ext.mk₀ f).comp h.extClass (zero_add 1) = 0 ↔ _
  constructor
  · intro e
    obtain ⟨g, hg⟩ := Ext.covariant_sequence_exact₃ P h _ _ e
    obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective P S.X₂).surjective g
    refine ⟨a, (Ext.mk₀_bijective P S.X₃).injective ?_⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact hg
  · rintro ⟨a, rfl⟩
    rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero,
      h.comp_extClass, Ext.comp_zero]

theorem boundary_surj (hv : Subsingleton (Ext.{w} P S.X₂ 1)) :
    Function.Surjective (boundary P h) := by
  intro x
  obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ P h x (hv.elim _ _) (zero_add 1)
  obtain ⟨a, rfl⟩ := (Ext.mk₀_bijective P S.X₃).surjective y
  exact ⟨a, hy⟩

include h in
theorem higher (n : ℕ) (hv : Subsingleton (Ext.{w} P S.X₂ (n + 1)))
    (hw : Subsingleton (Ext.{w} P S.X₃ n)) : Subsingleton (Ext.{w} P S.X₁ (n + 1)) := by
  have H (x : Ext.{w} P S.X₁ (n + 1)) : x = 0 := by
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ P h x (hv.elim _ _) rfl
    rw [← hy, hw.elim y 0, Ext.zero_comp]
  exact ⟨fun x y => (H x).trans (H y).symm⟩

end
end GLC1.ProjectiveLine.Cohomology
