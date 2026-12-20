import GLCApexGlueNamed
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

/-- A named edge in an initial cocone category with a prescribed tip.
The homotopy between tip maps supplies a triangle over the identity. -/
theorem exact_edge {x y : ConeData d 0} (hx : IsColimitVertex d x)
    (s : x.tip = Right.point X) (t : y.tip = Right.point Y) (g : X ⟶ Y)
    [Small.{u} (Rungs.Cell K)] (c : Caps K)
    (p : ∀ i, gen (named x s i ≫ g) = gen (named y t i)) :
    ∃ a : ConeData d 1, (under d).δ 1 a = x ∧ (under d).δ 0 a = y ∧ a.tip = edge g := by
  have ux := tip_eq s
  have uy := tip_eq t
  subst X Y
  obtain ⟨a,l,r⟩ := Square.initial_edge hx y
  obtain ⟨f,hf⟩ := chain_of_edge (X:=tip x) (Y:=tip y) a.tip
    ((congrArg ConeData.tip l).trans s) ((congrArg ConeData.tip r).trans t)
  have eq : gen g = gen (f ≫ 𝟙 _) := by
    rw [comp_id]
    apply detect c hx
    intro i
    rw [triangle a l r f hf]
    simpa only [named_leg] using p i
  obtain ⟨u,i,j⟩ := (homotopy_iff_mappingEdge k _ _).mp ((mappingGen_eq_iff k _ _).mp eq)
  obtain ⟨v,w,z⟩ := withPath_faces f (𝟙 _) u j g i
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  let b := (under d).σ 0 y
  have be : (under d).δ 1 b = y := congrFun ((under d).δ_comp_σ_succ (i:=(0 : Fin 1))) y
  have bt : b.tip = edge (𝟙 (tip y)) := by
    rw [ConeRotation.identity_edge]
    exact congrArg ((ambient k).σ 0) (simplicialNerveVertices.injective rfl)
  obtain ⟨Q,F,G,H⟩ := Assembly.Frame.one_horn (Assembly.target_lifts d) a b
    (r.trans be.symm) (withPath f (𝟙 _) u j) (v.trans hf.symm) (w.trans bt.symm)
  refine ⟨(under d).δ 1 Q,?_,?_,(congrArg ((ambient k).δ 1) H).trans z⟩
  · exact (SSet.δ_comp_δ_apply (le_refl (1 : Fin 2)) Q).symm.trans
      ((congrArg ((under d).δ 1) F).trans l)
  exact (SSet.δ_comp_δ_apply (le_refl (0 : Fin 2)) Q).trans
    ((congrArg ((under d).δ 0) G).trans (congrFun ((under d).δ_comp_σ_self (i:=(0 : Fin 1))) y))

end GLCFoundations.ApexGlue
