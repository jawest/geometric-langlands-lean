import GLCChartColimitIndex
import GLCChartColimitRestricted
import Mathlib.CategoryTheory.WithTerminal.Basic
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

open CategoryTheory.Limits
variable (J : Type)

abbrev Family := WalkingParallelFamily J
abbrev Index := WithTerminal (Family J)
abbrev top : Index J := WithTerminal.star
abbrev finalPoint : IsTerminal (top J) := WithTerminal.starTerminal

theorem filtered : IsFiltered (Index J) where
  nonempty := ⟨top J⟩
  cocone_objs _ _ := ⟨top J,default,default,trivial⟩
  cocone_maps _ _ _ _ := ⟨top J,default,(finalPoint J).hom_ext _ _⟩

def includeBase : BranchRect.K.{1} J ⟶ shape (Index J) where
  app _ x := ULift.up (x.down ⋙ WithTerminal.incl)
  naturality _ _ _ := rfl

abbrev chart : EndCap (includeBase J) := enter (cap (finalPoint J)) _

variable {J}
abbrev line (i : J) : WithTerminal.of (WalkingParallelFamily.zero : Family J) ⟶
    WithTerminal.of WalkingParallelFamily.one := WithTerminal.incl.map (BranchRect.branch i)

theorem parallel {i j : J} (h : i ≠ j) : line i ≠ line j ∧
    line i ≫ WithTerminal.homFrom _ = line j ≫ WithTerminal.homFrom _ := by
  refine ⟨fun a => ?_,(finalPoint J).hom_ext _ _⟩
  have b := WithTerminal.incl.map_injective a
  exact h (WalkingParallelFamily.Hom.line.inj b)

variable {B : SSet.{1}} [SSet.Quasicategory B] {d : shape (Index J) ⟶ B}
theorem family_iff (z : ConeData d 0) :
    IsColimitVertex d z ↔ Universal (X:=under (includeBase J ≫ d)) ((chart J).reach z) :=
  enter_iff (normal (finalPoint J)) (includeBase J) z

end GLCFoundations.ChartColimit
