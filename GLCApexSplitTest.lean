import GLCApexSplitAssembly
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexSplit
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open FieldStages (model)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}
variable {J : Type u} [SmallCategory J] {g : shape J ⟶ ambient k}

namespace Example
open Neighborhood.Example (wide)
open WindowGlue.Example (D mixedAt)
open RayCone.Example (cell)
open FiberCone.Cospan (line)
open FieldStages.Weights.Telescope.Compact.Example (line_good)
open ApexGlue.Example (plan)

attribute [local instance] ApexGlue.Example.wide_quasi ApexGlue.Example.small_wide

/-- Test the mixed cells of the *change of apex edge*, over both
incomparable neighborhoods. They agree on common inputs but the two
oppositely signed tracks in their common sheet remain distinct. -/
theorem regression :
    (¬ Countable (Rungs.Core wide)) ∧ (¬ WindowGlue.Example.piece 1 ≤ WindowGlue.Example.piece 2) ∧ (¬ WindowGlue.Example.piece 2 ≤ WindowGlue.Example.piece 1) ∧
    ∃ (q : ConeData plan.apex 0) (z : ApexGlue.Joined plan q)
      (e : ConeData (tested line D) 1),
      (under (tested line D)).δ 1 e = applied line z ∧
      ((under (tested line D)).δ 0 e).tip = Right.point (stageUnion line (G D)) ∧
      Tiles line z e ∧
      let F := (WindowGlue.read (tested line D)).app (op ⦋1⦌) e
      (∀ u, mixedAt _ F 1 u = mixedAt _ F 2 u) ∧
      mixedAt _ F 1 (cell 1 1 0) ≠ mixedAt _ F 2 (cell 2 0 1) := by
  obtain ⟨q,z,e,_,_,s,t,m,_⟩ := assembly Neighborhood.Example.filtered D (A:=line) (line_good 0)
  exact ⟨Neighborhood.Example.uncountable,WindowGlue.Example.separate (by decide) (by decide),
    WindowGlue.Example.separate (by decide) (by decide),q,z,e,s,t,m,
    WindowGlue.Example.same _ _ 1 2, WindowGlue.Example.mixed_ne _⟩

end Example

end GLCFoundations.ApexSplit
