import GLCChartColimitTransport
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChartColimit
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open Lifting (BeforeLast)
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped FieldStages.Weights LinearPost
open FieldStages.Weights (Ch ambient)
open CategoryTheory.Limits LinearPost
open Spaces (applyCone)
namespace Example
abbrev rational := FiberCone.Cospan.line
abbrev f : Bool → (rational ⟶ rational) := fun i => if i then 𝟙 rational else 0

def sequence : Index Bool ⥤ Ch ℚ :=
  WithTerminal.lift (parallelFamily f) (fun _ => (0 : _ ⟶ rational)) (by
    intro i j a
    exact comp_zero)

abbrev D := nerveDiagram sequence
abbrev z := (cap (finalPoint Bool)).baseCone D

theorem along (b : Bool) : D.app _ (interval (line b)) = edge (f b) := by
  change strict ((ComposableArrows.mk₁ (line b)) ⋙ sequence) = strict (ComposableArrows.mk₁ _)
  apply congrArg strict
  exact ComposableArrows.ext₁ rfl rfl (by simp only [eqToHom_refl,id_comp,comp_id];rfl)

theorem distinct :
    (D ≫ toModules rational).app _ (interval (line false)) ≠
      (D ≫ toModules rational).app _ (interval (line true)) := by
  intro a
  change (toModules rational).app _ (D.app _ _) = (toModules rational).app _ (D.app _ _) at a
  rw [along,along,edge_eq,edge_eq] at a
  have e := edge_injective a
  apply PairRect.Sample.nontrivial
  refine e.trans ?_
  change FiberCone.push ℚ rational (𝟙 rational) = _
  rw [FiberCone.push_eq,postcompose_id,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id]
  rfl

theorem colimit : IsColimitVertex D z := by
  letI : SSet.Quasicategory (ambient ℚ) := mappingNerve_quasicategory ℚ
  exact terminal_colimit (normal (finalPoint Bool)) D

theorem regression :
    IsFiltered (Index Bool) ∧ line false ≠ line true ∧
    IsColimitVertex (D ≫ Spaces.toSpaces rational) (applyCone (Spaces.toSpaces rational) z) ∧
    ∃ p : BranchRect.Steps (BranchRect.input ((chart Bool).reach (image rational z))),
      IsColimitVertex (strictD p ≫ toKan ℚ) (applyCone (toKan ℚ) (cone p)) := by
  obtain ⟨p⟩ := BranchRect.assemble (BranchRect.input ((chart Bool).reach (image rational z)))
  have h := mapped_colimit rational z colimit p
  exact ⟨filtered _,(parallel (show false ≠ true by decide)).1,(field_iff rational z p).mpr h,p,h⟩
end Example

end GLCFoundations.ChartColimit
