import GLCApexCutField
import GLCApexCutRational

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ApexCut
open scoped Classical FieldStages.Weights
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights (ambient)
open Cylinder (Witness)
variable {J : Type u} {S T : SSet.{u+1}} {d : shape (Finset J) ⟶ S}

namespace Rational
open FieldStages.Weights (Ch)
open FieldStages.Weights.Telescope.Idem.Projector

/-- The rank-two projection prevents a sweep based at the empty set. -/
theorem blocked : ¬ Reversible diagram := by
  intro w
  have h := w cut
  rw [spoke_eq,before,inverse_iff] at h
  exact lost h.some.isIso

theorem beyond_cut : Reversible (tail cut diagram) := by
  apply (reversible_iff cut diagram).mpr
  intro a l
  by_cases y : 1 ∈ a
  · rw [beyond l y,inverse_iff]
    exact ⟨triangles⟩
  rw [readEdge l (SimplexCategory.const ⦋1⦌ ⦋2⦌ 1) rfl (by
    unfold level
    rw [if_pos (l (show 0 ∈ cut by decide)),if_neg y]
    rfl)]
  let pt := (ambient ℚ).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op face
  have e : (ambient ℚ).σ 0 pt =
      (ambient ℚ).map (SimplexCategory.const ⦋1⦌ ⦋2⦌ 1).op face := by
    change (ambient ℚ).map (SimplexCategory.σ (0 : Fin 1)).op
      ((ambient ℚ).map _ face) = _
    rw [← FunctorToTypes.map_comp_apply]
    rfl
  rw [← e]
  exact Capped.identity _

theorem absolute_test :
    ¬ Reversible diagram ∧ Reversible (tail cut diagram) ∧
    diagram.app _ (interval (homOfLE (show cut ≤ later by decide))) = edge addDisk ∧
    ¬ IsIso addDisk ∧ Example.measure (removeDisk ≫ addDisk - 𝟙 Example.complex) = -1 ∧
    ∃ x : ConeData diagram 0, IsColimitVertex _ x ∧
      ∀ A : Ch ℚ, IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI := Spaces.quasicategory.{0}
  obtain ⟨x,e,h⟩ := exists_absolute cut beyond_cut
  exact ⟨blocked,beyond_cut,beyond _ (by decide),noniso,signed,x,e,fun A => h _ (Spaces.toSpaces A)⟩

end Rational

end GLCFoundations.ApexCut
