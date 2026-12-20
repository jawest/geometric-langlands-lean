import GLCApexGlueTransfer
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
  [SSet.Quasicategory K] (h : Neighborhood.coneCondition K) [Small.{u} (Rungs.Cell K)]

include h in
/-- Every target cone occurs, including targets with arbitrary
higher cells. The supplied cone itself is retained. -/
theorem pair_target (y : ConeData d 0) :
    ∃ r : ConeData a.apex 0, ∃ w : Joined a r, w.cone = y := by
  obtain ⟨q,hq⟩ := has_apex_colimit a.apex
  obtain ⟨g,p⟩ := inverse a y h hq
  obtain ⟨m,s,t⟩ := post q g
  let r := (under a.apex).δ 0 m
  have et : r.tip = Right.point (tip y) :=
    (congrArg ((ambient k).δ 0) t).trans (simplicialNerveVertices.injective rfl)
  have l (i : Window K) :
      ∃ u : ApexNet.U d i _⦋1⦌, (ApexNet.U d i).δ 1 u = x.atW i ∧
        (ApexNet.U d i).δ 0 u = (restrict i.val.ι (d:=d) rfl).app _ y ∧
        u.tip = r.cells.app _ (node i) := by
    obtain ⟨f,ef,hf⟩ := readPost (node i) s (show (under a.apex).δ 0 m = r from rfl) t
    letI := window_small i
    let b := (restrict i.val.ι (d:=d) rfl).app _ y
    have e : b.tip = Right.point (tip y) := simplicialNerveVertices.injective rfl
    rw [ef]
    apply exact_edge (x.initial i) (name a i) e f (of_finite i.property.2.2)
    intro v
    have eq : leg y v.val = named b e v :=
      edge_injective ((leg_exists y v.val).choose_spec.symm.trans
        (named_exists b e v).choose_spec)
    change gen (inside a i v ≫ f) = _
    rw [gen_comp,hf,p,← gen_comp,out_eq,eq]
  choose b e z w using l
  exact ⟨r,⟨y,(show y.tip = Right.point (tip y) from simplicialNerveVertices.injective rfl).trans et.symm,b,e,z,w⟩,rfl⟩

end GLCFoundations.ApexGlue
