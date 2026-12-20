import GLCApexGlueSize
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

/-- All vertices of an entire finite flag subcomplex admit one
upper window, without choosing a cofinal sequence. -/
theorem cap_index [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
    {A : (Index K).Subcomplex} (q : Finite (Rungs.Core (A : SSet))) :
    Nonempty (EndCap A.ι) := by
  letI := Rungs.cells_count (K:=(A : SSet)) (@Finite.to_countable _ q) 0
  obtain ⟨W,b⟩ := Neighborhood.upper h (fun z : (A : SSet) _⦋0⦌ => z.val.obj 0)
  have l {n : ℕ} (z : (A : SSet) _⦋n⦌) (i : Fin (n+1)) : z.val.obj i ≤ W :=
    b ((A : SSet).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op z)
  let p {n : ℕ} (z : (A : SSet) _⦋n⦌) : Patch (Window K) n :=
    ⟨z.val,W,fun i => homOfLE (l z i),fun _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨{
    top := ComposableArrows.mk₀ W
    add := fun z => (p z).word
    head := fun z => (p z).first
    tail := fun z => (p z).tip_eq
    pull := fun f z => (p z).pull_word f }⟩

theorem window_small (W : Window K) : Small.{u} (Rungs.Cell (W.val : SSet)) := by
  letI := Neighborhood.all_cells W.property.1
  infer_instance

end GLCFoundations.ApexGlue
