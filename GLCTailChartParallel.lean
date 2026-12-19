import GLCTailChartField
import GLCLimitLines
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open scoped LinearPost FieldStages.Weights
open LinearPost
open ChartColimit.Example (rational)

namespace Rational
abbrev exampleD := onShape (place Bool) ≫ ChartColimit.Example.D

theorem distinct (n : ℕ) :
    (exampleD ≫ toModules rational).app _ (interval ((stage Bool n).map (line false))) ≠
    (exampleD ≫ toModules rational).app _ (interval ((stage Bool n).map (line true))) := by
  have e (i : Bool) :
      (onShape (place Bool)).app _ (interval ((stage Bool n).map (line i))) = interval (line i) :=
    ULift.ext _ _ (ComposableArrows.ext₁ rfl rfl (by rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id];rfl))
  change (ChartColimit.Example.D ≫ toModules rational).app _ ((onShape (place Bool)).app _ _) ≠
    (ChartColimit.Example.D ≫ toModules rational).app _ ((onShape (place Bool)).app _ _)
  rw [e,e]
  exact ChartColimit.Example.distinct

theorem regression :
    IsFiltered (Site Bool) ∧ Capped.NoWeakTop (Site Bool) ∧
    (stage Bool 0).map (line false) ≠ (stage Bool 0).map (line true) ∧
    ∃ z : ConeData exampleD 0, IsColimitVertex exampleD z ∧
      IsColimitVertex (exampleD ≫ Spaces.toSpaces rational)
        (Spaces.applyCone (Spaces.toSpaces rational) z) := by
  obtain ⟨z,e⟩ := exists_extension exampleD
  have a := of_extension exampleD z e
  exact ⟨inferInstance,unbounded _,(branches 0 (show false ≠ true by decide)).1,z,a.1,
    a.2 rational (FieldStages.Weights.Telescope.Compact.Example.line_good 0)⟩
end Rational

end GLCFoundations.TailChart
