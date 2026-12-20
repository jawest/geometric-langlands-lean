import GLCApexGlueIso
import GLCApexGlueLift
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

open FieldStages.Weights.Telescope.Idem.Transfer (criterion)
variable {x : ApexNet.Local d} (a : ApexNet.Plan x (𝟙 (Index K)))
  (q : ConeData a.apex 0)

/-- Global cone, actual coincidence of tips, and a comparison in
each full local cocone category over the exact supplied leg. -/
structure Joined where
  cone : ConeData d 0
  atTip : cone.tip = q.tip
  step : ∀ i, ApexNet.U d i _⦋1⦌
  start : ∀ i, (ApexNet.U d i).δ 1 (step i) = x.atW i
  finish : ∀ i, (ApexNet.U d i).δ 0 (step i) =
    (restrict i.val.ι (d:=d) rfl).app _ cone
  over : ∀ i, (step i).tip = q.cells.app _ (node i)

theorem join {b : ConeData d 0} (f : tip b ⟶ tip q)
    (e : ∀ (i : Window K) (v : (i.val : SSet) _⦋0⦌),
      gen (leg b v.val ≫ f) = gen (inside a i v ≫ leg q (node i))) :
    ∃ (z : Joined a q) (u : ConeData d 1), (under d).δ 1 u = b ∧
      (under d).δ 0 u = z.cone ∧ u.tip = edge f := by
  obtain ⟨u,s,t⟩ := post b f
  let y := (under d).δ 0 u
  have r : y.tip = Right.point (tip q) :=
    (congrArg ((ambient k).δ 0) t).trans (simplicialNerveVertices.injective rfl)
  have steps (i : Window K) :
      ∃ l : ApexNet.U d i _⦋1⦌, (ApexNet.U d i).δ 1 l = x.atW i ∧
        (ApexNet.U d i).δ 0 l = (restrict i.val.ι (d:=d) rfl).app _ y ∧
        l.tip = edge (leg q (node i)) := by
    letI := window_small i
    let w := (restrict i.val.ι (d:=d) rfl).app _ y
    have p : w.tip = Right.point (tip q) := r
    apply exact_edge (x.initial i) (name a i) p _ (of_finite i.property.2.2)
    intro v
    obtain ⟨g,m,bg⟩ := readPost v.val s (show (under d).δ 0 u = y from rfl) t
    have eq : g = named w p v := edge_injective (m.symm.trans (named_exists w p v).choose_spec)
    exact (e i v).symm.trans (bg.symm.trans (congrArg gen eq))
  choose l l₁ l₀ lt using steps
  have eq : y.tip = q.tip := r.trans (simplicialNerveVertices.injective rfl)
  exact ⟨⟨y,eq,l,l₁,l₀,fun i => (lt i).trans (leg_exists q _).choose_spec.symm⟩,u,s,rfl,t⟩

variable [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
  [Small.{u} (Rungs.Cell K)]

include h in
/-- Transfer the supplied apex colimit by an equivalence of tips. The
auxiliary colimit of d is provided by the existing small-shape theorem. -/
theorem assemble (hq : IsColimitVertex a.apex q) :
    ∃ z : Joined a q, IsColimitVertex d z.cone := by
  have small (i : ℕ) : Small.{u} (K.nonDegenerate i) :=
    small_of_injective (f:=fun z : K.nonDegenerate i => (⟨i,z.val⟩ : Rungs.Cell K))
      (fun _ _ e => Subtype.ext (eq_of_heq (Sigma.mk.inj e).2))
  obtain ⟨b,hb⟩ := Assembly.Union.Tower.small_colimit d small
  obtain ⟨f,e⟩ := forward a h q hb
  obtain ⟨z,u,s,t,r⟩ := join a q f e
  refine ⟨z,(criterion hb s t).mpr ?_⟩
  rw [r]
  exact (ConeRotation.gen_iff (X:=ambient k) (qedge f)).mpr (iso a h hb hq f e)

end GLCFoundations.ApexGlue
