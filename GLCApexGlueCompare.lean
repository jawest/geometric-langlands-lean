import GLCApexGlueDeform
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

open MonoidalCategory PathExtension EndpointPath
open FilteredField.SpaceBridge (Out)
open WindowGlue (localMaps mapping)

theorem transport {P S : SSet.{u+1}} (l : P ≅ S) (f : P ⟶ P) (h : Deforms f) :
    Deforms (l.inv ≫ f ≫ l.hom) := by
  obtain ⟨H,s,t⟩ := h
  refine ⟨(l.inv ▷ I) ≫ H ≫ l.hom,?_,?_⟩
  · rw [← assoc,show endpoint _ 0 ≫ (l.inv ▷ I) = l.inv ≫ endpoint _ 0 from rfl,
      assoc,← assoc (endpoint _ _),s,id_comp,Iso.inv_hom_id]
  rw [← assoc,show endpoint _ 1 ≫ (l.inv ▷ I) = l.inv ≫ endpoint _ 1 from rfl,
    assoc,← assoc (endpoint _ _),t]

variable {x : ApexNet.Local d} {a : ApexNet.Plan x (𝟙 (Index K))}
  {q : ConeData a.apex 0} [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
  [Small.{u} (Rungs.Cell K)]

/-- At every target the compatible restrictions are homotopy equivalent
to outgoing right maps of apex cocones. Both maps preserve the entire
tip simplex. The two homotopies are in simplicial sets. -/
theorem comparison (z : Joined a q) (hq : IsColimitVertex a.apex q) (y : ConeData d 0) :
    ∃ (r : ConeData a.apex 0) (w : Joined a r) (_ : w.cone = y)
      (F : Out q r ⟶ (localMaps z.cone w.cone).sections)
      (G : (localMaps z.cone w.cone).sections ⟶ Out q r),
      let p := (mapping z.cone w.cone h).inv ≫ z.tips w
      F ≫ p = Maps.act (target a.apex) q r ∧ G ≫ Maps.act (target a.apex) q r = p ∧
      Deforms (F ≫ G) ∧ Deforms (G ≫ F) := by
  obtain ⟨r,w,e⟩ := pair_target a h y
  obtain ⟨F,s⟩ := z.to_global w h hq
  obtain ⟨G,t⟩ := z.to_apices w h hq
  let L := mapping z.cone w.cone h
  refine ⟨r,w,e,F ≫ L.hom,L.inv ≫ G,?_,?_,deform hq _,?_⟩
  · change (F ≫ L.hom) ≫ L.inv ≫ _ = _
    rw [assoc,Iso.hom_inv_id_assoc,s]
  · rw [assoc,t]
  rw [assoc,← assoc G]
  exact transport L _ (deform ((z.initial_iff h).mp hq) _)

include h in
/-- Entry point for the actual diagram from ApexNet. -/
theorem field (d : K ⟶ ambient k) :
    ∃ (q : ConeData (ApexNet.comparison d).apex 0) (z : Joined (ApexNet.comparison d) q),
      IsColimitVertex (ApexNet.comparison d).apex q ∧ IsColimitVertex d z.cone ∧
      ∀ y : ConeData d 0, Reflection.contracts (localMaps z.cone y).sections := by
  obtain ⟨q,hq⟩ := has_apex_colimit (ApexNet.comparison d).apex
  obtain ⟨z,hz⟩ := assemble _ q h hq
  exact ⟨q,z,hq,hz,(z.outgoing h).mp hq⟩

end GLCFoundations.ApexGlue
