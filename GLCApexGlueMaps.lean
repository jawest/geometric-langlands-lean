import GLCApexGlueCylinder
import GLCApexGluePair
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

open SpaceBridge (Out)
variable {x : ApexNet.Local d} {a : ApexNet.Plan x (𝟙 (Index K))}
  {q r : ConeData a.apex 0}

namespace Joined
variable (z : Joined a q) (w : Joined a r)

abbrev tips : Out z.cone w.cone ⟶ Right.space q.tip r.tip :=
  @Reflection.onRight (under d) (ambient k) z.cone w.cone q.tip r.tip (Cocones.target d) z.atTip w.atTip

variable [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
  [Small.{u} (Rungs.Cell K)]

include h in
theorem to_global (hq : IsColimitVertex a.apex q) :
    ∃ F : Out q r ⟶ Out z.cone w.cone, F ≫ z.tips w = Maps.act (Cocones.target a.apex) q r := by
  apply lift (z.tips w) (left (b:=z.cone) (y:=w.cone) z.atTip w.atTip) _ (hq.2 r)
  intro i
  have l := Assembly.start_zero i
  have t := Assembly.target_zero i
  obtain ⟨f,e⟩ := chain_of_edge (X:=tip q) (Y:=tip r) i.val.tip
    ((congrArg ConeData.tip l).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans (simplicialNerveVertices.injective rfl))
  have eq (v) : gen (z.path v ≫ f) = gen (w.path v) := by
    obtain ⟨j,p⟩ := Neighborhood.covers h _ v
    let u : (j.val : SSet) _⦋0⦌ := ⟨v,p⟩
    change gen (z.path u.val ≫ f) = gen (w.path u.val)
    rw [gen_comp,← z.agrees j u,← gen_comp,assoc,gen_comp (inside a j u),
      triangle i.val l t f e,← gen_comp,w.agrees]
  obtain ⟨b,s,g,k⟩ := exact_edge ((z.initial_iff h).mp hq) z.target w.target f
    (of_finite (Rungs.join_iff.mpr h)) eq
  obtain ⟨j,p⟩ := vertex b s g
  exact ⟨j,Subtype.ext ((congrArg ConeData.tip p).trans (k.trans e.symm))⟩

include h in
theorem to_apices (hq : IsColimitVertex a.apex q) :
    ∃ G : Out z.cone w.cone ⟶ Out q r, G ≫ Maps.act (Cocones.target a.apex) q r = z.tips w := by
  apply lift _ (left (b:=q) (y:=r) rfl rfl) _ (((z.initial_iff h).mp hq).2 w.cone)
  intro i
  have l := Assembly.start_zero i
  have t := Assembly.target_zero i
  obtain ⟨f,e⟩ := chain_of_edge (X:=tip q) (Y:=tip r) i.val.tip
    ((congrArg ConeData.tip l).trans z.target) ((congrArg ConeData.tip t).trans w.target)
  have eq (v) : gen (leg q v ≫ f) = gen (leg r v) := by
    obtain ⟨j,rfl⟩ : ∃ j, v = node j := ⟨v.obj 0,ComposableArrows.ext₀ rfl⟩
    exact z.reflects w (read_edge i.val l t z.target w.target e) j
  letI := small_cells (small_index (K:=K))
  have c : Caps (Index K) := fun _ => cap_index h (Rungs.finite_hull _)
  obtain ⟨b,s,g,k⟩ := exact_edge hq (X:=tip q) (Y:=tip r)
    (simplicialNerveVertices.injective rfl) (simplicialNerveVertices.injective rfl) f c
    (fun v => by simpa only [named_leg] using eq v)
  obtain ⟨j,p⟩ := vertex b s g
  exact ⟨j,Subtype.ext ((congrArg ConeData.tip p).trans (k.trans e.symm))⟩

end Joined

end GLCFoundations.ApexGlue
