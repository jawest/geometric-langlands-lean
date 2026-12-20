import GLCApexGlueTrack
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

/-- Composite legs of an actual cocone on the diagram of apices. -/
def via (q : ConeData a.apex 0) (v : K _⦋0⦌)
    (e : v ∈ i.val.obj (op ⦋0⦌)) : objAt d v ⟶ tip q :=
  inside a i ⟨v,e⟩ ≫ leg q (node i)

omit [SSet.Quasicategory K] in
theorem higher (q : ConeData a.apex 0) (v : K _⦋0⦌)
    (e : v ∈ i.val.obj (op ⦋0⦌)) (r : i ≤ j) :
    gen (via a q (i:=i) v e) =
      gen (via a q (i:=j) v ((show i.val ≤ j.val from r) _ e)) := by
  have t := commute a r ⟨v,e⟩
  rw [via,via,gen_comp,← along a q r,← gen_comp,← assoc,
    gen_comp (_ ≫ _),t,← gen_comp]

include h in
theorem independent (q : ConeData a.apex 0) (v : K _⦋0⦌)
    (e : v ∈ i.val.obj (op ⦋0⦌)) (r : v ∈ j.val.obj (op ⦋0⦌)) :
    gen (via a q (i:=i) v e) = gen (via a q (i:=j) v r) := by
  obtain ⟨W,l,b⟩ := Neighborhood.directed h i j
  exact (higher a q (i:=i) (j:=W) v e l).trans (higher a q (i:=j) (j:=W) v r b).symm

def route (q : ConeData a.apex 0) (v : K _⦋0⦌) : objAt d v ⟶ tip q :=
  via a q (i:=(Neighborhood.covers h _ v).choose) v (Neighborhood.covers h _ v).choose_spec

theorem route_eq (q : ConeData a.apex 0) (i : Window K) (v : (i.val : SSet) _⦋0⦌) :
    gen (route a h q v.val) = gen (inside a i v ≫ leg q (node i)) :=
  independent a h (i:=(Neighborhood.covers h _ v.val).choose) (j:=i) q _ (Neighborhood.covers h _ v.val).choose_spec v.property

theorem route_compatible (q : ConeData a.apex 0) : Compatible (route a h q) := by
  intro u v y l r f p
  subst u v
  obtain ⟨W,t⟩ := Neighborhood.covers h _ y
  let w : (W.val : SSet) _⦋1⦌ := ⟨y,t⟩
  let s := (W.val : SSet).δ 1 w
  let b := (W.val : SSet).δ 0 w
  have e : gen (f ≫ inside a W b) = gen (inside a W s) :=
    named_compatible _ (name a W) s b w rfl rfl f p
  change gen (f ≫ route a h q b.val) = gen (route a h q s.val)
  rw [gen_comp,route_eq a h q W b,route_eq a h q W s,← gen_comp,← assoc,
    gen_comp (_ ≫ _),e,← gen_comp]

include h in
/-- Read the supplied apex cocone on every window at once. -/
theorem forward [Small.{u} (Rungs.Cell K)] (q : ConeData a.apex 0) {b : ConeData d 0}
    (hb : IsColimitVertex d b) :
    ∃ f : tip b ⟶ tip q, ∀ (i : Window K) (v : (i.val : SSet) _⦋0⦌),
      gen (leg b v.val ≫ f) = gen (inside a i v ≫ leg q (node i)) := by
  obtain ⟨f,e⟩ := factor (of_finite (Rungs.join_iff.mpr h)) hb (route_compatible a h q)
  exact ⟨f,fun i v => (e v.val).trans (route_eq a h q i v)⟩

end GLCFoundations.ApexGlue
