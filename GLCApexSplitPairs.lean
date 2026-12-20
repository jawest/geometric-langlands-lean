import GLCApexSplitReduce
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

set_option maxHeartbeats 155000
open ApexGlue (Joined)
open ApexNet (U)
variable [Small.{u} (Rungs.Cell K)]
  {q : ConeData (ApexNet.comparison d).apex 0}
  {z : Joined (ApexNet.comparison d) q} {e : ConeData (tested A d) 1}

abbrev G (d : K ⟶ ambient k) := smallDiagram (ApexNet.comparison d)

omit [Small.{u} (Rungs.Cell K)] in
theorem read_port (A : Ch k) (g : shape J ⟶ ambient k) (i : J) :
    (R A).map (sec (Wide.stage g i)) ≫ enter A g i = port A g i := by
  rw [enter,← assoc,← Functor.map_comp,retract,CategoryTheory.Functor.map_id,id_comp]

/-- The actual edge into the new global cocone, with both ends named. -/
theorem long (m : Tiles A z e) (i : Label K) :
    ∃ u : U (tested A d) (index K i) _⦋1⦌,
      (U (tested A d) (index K i)).δ 1 u =
        (mapped (Spaces.toSpaces A) (index K i).val.ι d).app _ ((ApexNet.vertices d).atW (index K i)) ∧
      (U (tested A d) (index K i)).δ 0 u =
        (res A d i).app _ ((under (tested A d)).δ 0 e) ∧
      u.tip = edge (entry A (G d) i) := by
  obtain ⟨t,l,r,v⟩ := m i
  refine ⟨(U (tested A d) (index K i)).δ 1 t,?_,?_,v⟩
  · exact (SSet.δ_comp_δ_apply (le_refl (1 : Fin 2)) t).symm.trans
      ((congrArg ((U (tested A d) (index K i)).δ 1) l).trans (start z A i))
  exact (SSet.δ_comp_δ_apply (le_refl (0 : Fin 2)) t).trans
    ((congrArg ((U (tested A d) (index K i)).δ 0) r).trans
      (FunctorToTypes.naturality _ _ (res A d i) (SimplexCategory.δ (0 : Fin 2)).op e).symm)

abbrev reach (m : Tiles A z e) (i : Label K) := (long m i).choose

/-- Pairwise matching uses preservation on the countable window itself. -/
theorem matchPair (a : PerfectNerve.Good A) (m : Tiles A z e) {i j : Label K} (h : i ≤ j) :
    ∃ t : U (tested A d) (index K i) _⦋2⦌,
      (U (tested A d) (index K i)).δ 2 t =
        ApexNet.edge (ApexNet.tested d A a) (show index K i ≤ index K j from h) ∧
      (U (tested A d) (index K i)).δ 1 t = reach m i ∧
      (U (tested A d) (index K i)).δ 0 t =
        (ApexNet.cut (tested A d) (show index K i ≤ index K j from h)).app _ (reach m j) := by
  let p : index K i ≤ index K j := h
  have u := ApexNet.ends (ApexNet.tested d A a) p
  have f := (long m i).choose_spec
  have g := (long m j).choose_spec
  apply Assembly.Frame.triangle
  · unfold Assembly.src
    rw [u.1]
    exact Assembly.anchored_of_initial (ApexNet.preserved d A a _)
  · exact f.1.trans u.1.symm
  · exact f.2.1.trans ((congrArg ((ApexNet.cut (tested A d) p).app _) g.2.1).symm.trans
      (FunctorToTypes.naturality _ _ (ApexNet.cut (tested A d) p) (SimplexCategory.δ (0 : Fin 2)).op _))
  exact u.2.trans ((congrArg ((ApexNet.cut (tested A d) p).app _) g.1).symm.trans
    (FunctorToTypes.naturality _ _ (ApexNet.cut (tested A d) p) (SimplexCategory.δ (1 : Fin 2)).op _))

end GLCFoundations.ApexSplit
