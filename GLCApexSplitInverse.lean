import GLCApexSplitBridge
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

open Spaces.Straight (Hom)
open SpaceBridge (plain forward)
open SimplicialModule (underlyingMap)
variable [IsFiltered J] {w : ConeData g 0}

theorem comparison (a : PerfectNerve.Good A) (hw : IsColimitVertex g w) :
    ∃ b : (R A).obj (tip w) ⟶ union A g,
      Hom (𝟙 _) (augment A hw ≫ b) ∧ Hom (𝟙 _) (b ≫ augment A hw) := by
  obtain ⟨v,⟨H,l,r,_⟩,⟨G,h,e,_⟩⟩ := SpaceBridge.based (strict g) a
  let u : union A g ⟶ (R A).obj (point (strict g)) := forward A (strict g)
  let b : (R A).obj (point (strict g)) ⟶ union A g := underlyingMap v
  have m : Hom (𝟙 _) (u ≫ b) := ⟨H,l,r⟩
  have t : Hom (𝟙 _) (b ≫ u) := ⟨G,h,e⟩
  let c := (R A).map ((apexIso hw).hom ≫ sec _)
  let s := (R A).map (pr _ ≫ (apexIso hw).inv)
  have cs : c ≫ s = 𝟙 _ := by
    unfold c s
    rw [← Functor.map_comp,assoc,← assoc (sec _),retract,id_comp,Iso.hom_inv_id]
    exact (R A).map_id _
  have sc : Hom (𝟙 _) (s ≫ c) := by
    unfold c s
    rw [← Functor.map_comp,assoc,Iso.inv_hom_id_assoc,Functor.map_comp]
    exact restore _ _
  have eq : augment A hw = u ≫ c := by unfold c; rw [Functor.map_comp]; rfl
  refine ⟨s ≫ b,?_,?_⟩
  · rw [eq,assoc,← assoc c,cs,id_comp]; exact m
  have p := (t.pre s).post c
  rw [comp_id,assoc,assoc] at p
  rw [eq,assoc]
  exact sc.trans p

theorem recovery (a : PerfectNerve.Good A) (hw : IsColimitVertex g w) :
    ∃ b : (R A).obj (tip w) ⟶ union A g,
      Hom (𝟙 _) (b ≫ augment A hw) ∧
      ∀ i, Hom ((R A).map (Wide.inc w i) ≫ b) (enter A g i) := by
  obtain ⟨b,l,r⟩ := comparison a hw
  refine ⟨b,r,fun i => ?_⟩
  have e := (commutes A hw i).post b
  have m := l.pre (enter A g i)
  rw [assoc] at e
  rw [comp_id] at m
  exact e.trans m.symm

end GLCFoundations.ApexSplit
