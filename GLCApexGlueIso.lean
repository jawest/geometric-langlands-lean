import GLCApexGlueForward
import GLCApexGlueInverse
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

variable {x : ApexNet.Local d} (a : ApexNet.Plan x (𝟙 (Index K)))
  {i j : Window K} [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
variable [Small.{u} (Rungs.Cell K)] {q : ConeData a.apex 0} {b : ConeData d 0}

include h in
/-- Both inverse equations are tested against all coherent legs.
On the return trip this requires detection at two levels. -/
theorem iso (hb : IsColimitVertex d b) (hq : IsColimitVertex a.apex q)
    (f : tip b ⟶ tip q)
    (e : ∀ (i : Window K) (v : (i.val : SSet) _⦋0⦌),
      gen (leg b v.val ≫ f) = gen (inside a i v ≫ leg q (node i))) :
    IsIso (gen f) := by
  obtain ⟨g,r⟩ := inverse a b h hq
  refine ⟨gen g,?_,?_⟩
  · rw [← gen_comp,← gen_id]
    apply detect (of_finite (Rungs.join_iff.mpr h)) hb
    intro z
    obtain ⟨i,p⟩ := Neighborhood.covers h _ z
    let v : (i.val : SSet) _⦋0⦌ := ⟨z,p⟩
    change gen (leg b v.val ≫ _) = _
    rw [comp_id,← assoc,gen_comp (_ ≫ _),e i v,← gen_comp,assoc,
      gen_comp (inside a i v),r i,← gen_comp]
    exact out_eq a b i v
  rw [← gen_comp,← gen_id]
  letI := small_cells (small_index (K:=K))
  have c : Caps (Index K) := fun _ => cap_index h (Rungs.finite_hull _)
  apply detect c hq
  intro z
  obtain ⟨i,rfl⟩ : ∃ i, z = node i := ⟨z.obj 0,ComposableArrows.ext₀ rfl⟩
  rw [comp_id,← assoc,gen_comp (_ ≫ _),r i,← gen_comp]
  apply stage_detect a i
  intro v
  rw [← assoc,gen_comp (_ ≫ _),out_eq,← gen_comp]
  exact e i v

end GLCFoundations.ApexGlue
