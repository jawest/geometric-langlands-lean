import GLCReedyLifts
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
open CoherentNerve CochainComplex HomologicalComplex SimplicialModule
open scoped Classical ZeroObject
variable {k : Type u} [Field k] {F : ℕ → Ch k} (f : ∀ i, F i ⟶ F (i+1))
variable {A B C : Ch k} {i j : ℕ}
local notation "Q" => HomotopyCategory.quotient (Mod k) (ComplexShape.up ℤ)
open HomComplex SimplicialCategory MonoidalCategory PathExtension
open Mapping (Space)

namespace Delay
open Example (source line_good)
open Moore

abbrev lines (_ : ℕ) := Example.L
def stop (d i : ℕ) : lines i ⟶ lines (i+1) := if i < d then 𝟙 Example.L else 0
abbrev E := mappingModule ℚ source Example.L

theorem link_iff (d j : ℕ) :
    link (stop d) (Nat.zero_le j) = if j ≤ d then 𝟙 Example.L else 0 := by
  induction j with
  | zero =>
    rw [show link (stop d) (Nat.zero_le 0) = 𝟙 _ from Functor.OfSequence.map_id (stop d) 0,
      if_pos (Nat.zero_le d)]
  | succ j ih =>
    have a : link (stop d) (Nat.zero_le (j+1)) =
        link (stop d) (Nat.zero_le j) ≫ stop d j :=
      (Functor.OfSequence.map_comp (stop d) 0 j (j+1) (Nat.zero_le j) (Nat.le_succ j)).trans
        (congrArg (fun g => link (stop d) (Nat.zero_le j) ≫ g)
          (Functor.OfSequence.map_le_succ (stop d) j))
    rw [a,ih,stop]
    by_cases h : j < d
    · rw [if_pos h,if_pos h.le,if_pos (show j+1 ≤ d from h),id_comp]
    rw [if_neg h,if_neg (show ¬ j+1 ≤ d from h),comp_zero]

theorem arrow (d j : ℕ) :
    (push 1 source (link (stop d) (Nat.zero_le j))).hom Example.generator = 0 ↔ d < j := by
  rw [link_iff]
  split
  next h =>
    rw [push_id]
    exact iff_of_false (normalizedFieldMappingClass_ne_zero ℚ) (not_lt.mpr h)
  next h => exact iff_of_true (push_zero _ _) (lt_of_not_ge h)

abbrev atStage (d j : ℕ) (x : basedEdges E) : basedEdges E :=
  mapBasedEdge E ((maps source).map (link (stop d) (Nat.zero_le j))) x

/-- An actual based edge first admits a null triangle at stage d+1,
and also admits one after inclusion into the replacement colimit. -/
theorem delayed (d : ℕ) :
    ∃ x : basedEdges E, edgeClass E x = Example.generator ∧
      (∀ j, (∃ t : E _⦋2⦌, (E.δ 0).hom t = (atStage d j x).val ∧
        (E.δ 1).hom t = 0 ∧ (E.δ 2).hom t = 0) ↔ d < j) ∧
      ∃ t : regular (stop d) source _⦋2⦌,
        ((regular (stop d) source).δ 0).hom t = ((leg (stop d) source 0).app (op ⦋1⦌)).hom x.val ∧
        ((regular (stop d) source).δ 1).hom t = 0 ∧
        ((regular (stop d) source).δ 2).hom t = 0 := by
  obtain ⟨x,hx⟩ := edgeClass_surjective E Example.generator
  refine ⟨x,hx,fun j => ?_,?_⟩
  · refine (edgeClass_eq_iff_triangle E (atStage d j x) 0).symm.trans ?_
    rw [map_zero]
    let g : E ⟶ E := (maps source).map (link (stop d) (Nat.zero_le j))
    change edgeClass E (mapBasedEdge E g x) = 0 ↔ _
    rw [← edgeClass_naturality,hx]
    exact arrow d j
  let e := leg (stop d) source 0
  let Y := regular (stop d) source
  apply (edgeClass_eq_iff_triangle Y (mapBasedEdge E e x) 0).mp
  rw [map_zero,← edgeClass_naturality,hx]
  have hi := iso_evaluate (stop d) 1 (line_good 0)
  apply (asIso (effect 1 (evaluate (stop d) source))).toLinearEquiv.injective
  rw [map_zero]
  change (effect 1 e ≫ effect 1 (evaluate (stop d) source)).hom Example.generator = _
  rw [effect_comp,evaluate_leg]
  have h := over (stop d) 1 (Nat.zero_le (d+1)) source
  change (push 1 source (legMap (stop d) 0)).hom Example.generator = _
  rw [← h,ModuleCat.hom_comp,LinearMap.comp_apply,(arrow d (d+1)).mpr (Nat.lt_succ_self _),map_zero]
end Delay

end GLCFoundations.FieldStages.Weights.Telescope.Compact.Reedy
