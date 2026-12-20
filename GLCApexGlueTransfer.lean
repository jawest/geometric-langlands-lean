import GLCApexGlueRead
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
variable {x : ApexNet.Local d} {a : ApexNet.Plan x (𝟙 (Index K))}
  {q r : ConeData a.apex 0}

namespace Joined
variable (z : Joined a q) (w : Joined a r)
  [SSet.Quasicategory K] (h : Neighborhood.coneCondition K) [Small.{u} (Rungs.Cell K)]

include h in
/-- Any two outgoing comparison edges between paired cones have
the same class on tips when the source apex cone is initial. -/
theorem iso_iff (hq : IsColimitVertex a.apex q)
    (l : ConeData a.apex 1) (s : (under a.apex).δ 1 l = q) (t : (under a.apex).δ 0 l = r)
    (m : ConeData d 1) (u : (under d).δ 1 m = z.cone) (v : (under d).δ 0 m = w.cone) :
    IsIso (Cylinder.classOf (ambient k) l.tip) ↔ IsIso (Cylinder.classOf (ambient k) m.tip) := by
  obtain ⟨f,ef⟩ := chain_of_edge (X:=tip q) (Y:=tip r) l.tip
    ((congrArg ConeData.tip s).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans (simplicialNerveVertices.injective rfl))
  obtain ⟨g,eg⟩ := chain_of_edge (X:=tip q) (Y:=tip r) m.tip
    ((congrArg ConeData.tip u).trans z.target) ((congrArg ConeData.tip v).trans w.target)
  have eq : gen f = gen g := by
    letI := small_cells (small_index (K:=K))
    have c : Caps (Index K) := fun _ => cap_index h (Rungs.finite_hull _)
    apply detect c hq
    intro y
    obtain ⟨i,rfl⟩ : ∃ i, y = node i := ⟨y.obj 0,ComposableArrows.ext₀ rfl⟩
    exact (triangle l s t f ef _).trans (z.reflects w (read_edge m u v z.target w.target eg) i).symm
  rw [ef,eg]
  exact (ConeRotation.gen_iff (X:=ambient k) (qedge f)).trans
    ((show IsIso (gen f) ↔ IsIso (gen g) by rw [eq]).trans
      (ConeRotation.gen_iff (X:=ambient k) (qedge g)).symm)

include h in
theorem initial_iff :
    IsColimitVertex a.apex q ↔ IsColimitVertex d z.cone := by
  obtain ⟨q₀,hq⟩ := has_apex_colimit a.apex
  obtain ⟨z₀,hz⟩ := assemble a q₀ h hq
  obtain ⟨l,s,t⟩ := Square.initial_edge hq q
  obtain ⟨m,u,v⟩ := Square.initial_edge hz z.cone
  exact (criterion hq s t).trans ((z₀.iso_iff z h hq l s t m u v).trans
    (criterion hz u v).symm)

include h in
theorem outgoing :
    IsColimitVertex a.apex q ↔ ∀ y : ConeData d 0,
      Reflection.contracts (WindowGlue.localMaps z.cone y).sections := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact (z.initial_iff h).trans (WindowGlue.initial_iff z.cone h)

end Joined

end GLCFoundations.ApexGlue
