import GLCApexGlueAverage
import GLCApexGlueLeg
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

variable [Small.{u} (Rungs.Cell K)] (caps : Caps K)
  {b : ∀ i : K _⦋0⦌, objAt d i ⟶ T}
include caps

theorem partialCone (hb : Compatible b) (r : Slots K) :
    ∃ z : ConeData ((panel r).ι ≫ d) 0, z.tip = Right.point T ∧
      ∀ i (p : i ∈ (panel r).obj _), ∃ u : objAt d i ⟶ T,
        z.cells.app _ ⟨i,p⟩ = edge u ∧ gen u = gen (b i) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  let c : EndCap (panel r).ι := (caps r).some
  let j := c.top
  have l : (ambient k).δ 1 (edge (b j)) = (c.baseCone d).tip :=
    simplicialNerveVertices.injective rfl
  obtain ⟨a,s,t⟩ := Assembly.lift_edge (Assembly.target_lifts _) (c.baseCone d) (edge (b j)) l
  let z := (under _).δ 0 a
  have ht : z.tip = Right.point T :=
    (congrArg ((ambient k).δ 0) t).trans (simplicialNerveVertices.injective rfl)
  refine ⟨z,ht,?_⟩
  intro i p
  let v : (panel r : SSet) _⦋0⦌ := ⟨i,p⟩
  have hs : K.δ 1 (c.add v) = i := by
    change K.map (SimplexCategory.δ (1 : Fin 2)).op _ = _
    rw [show SimplexCategory.δ (1 : Fin 2) = Right.initial 0 from (Lifting.initial_face 0).symm]
    exact c.head v
  have ht' : K.δ 0 (c.add v) = j := by
    change K.map (SimplexCategory.δ (0 : Fin 2)).op _ = _
    rw [show SimplexCategory.δ (0 : Fin 2) = Right.tip 0 by ext a : 3;fin_cases a;rfl]
    exact c.tail v
  obtain ⟨f,hf⟩ := chain_of_edge (X:=objAt d i) (Y:=objAt d j) (d.app _ (c.add v))
    ((FunctorToTypes.naturality _ _ d (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
      ((congrArg (d.app _) hs).trans (simplicialNerveVertices.injective rfl)))
    ((FunctorToTypes.naturality _ _ d (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
      ((congrArg (d.app _) ht').trans (simplicialNerveVertices.injective rfl)))
  have he : (c.baseCone d).cells.app _ v = edge f := by
    change (ambient k).map (single 0).op (d.app _ (c.add v)) = _
    rw [show single 0 = 𝟙 ⦋1⦌ from by ext m : 3;fin_cases m <;> rfl,
      op_id,FunctorToTypes.map_id_apply]
    exact hf
  obtain ⟨u,q⟩ := chain_of_edge (X := objAt d i) (Y := T) (z.cells.app _ v)
    ((namedLeg v z).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg v z).tgt_eq.trans ht)
  obtain ⟨w,d,o⟩ := sides v s (show (under _).δ 0 a = z from rfl)
  refine ⟨u,q,?_⟩
  have h := gen_triangle f (b j) u (a.cells.app _ v)
    ⟨w.trans he,d.trans t,o.trans q⟩
  rw [← gen_comp] at h
  exact h.trans (hb i j (c.add v) hs ht' f hf)

theorem realize (ht : flat T) (hb : Compatible b) :
    ∃ z : ConeData d 0, z.tip = Right.point T ∧
      ∀ i, ∃ u : objAt d i ⟶ T, z.cells.app _ i = edge u ∧ gen u = gen (b i) := by
  choose z t h using partialCone caps hb
  let c : Family d T := ⟨z,t⟩
  refine ⟨c.glue ht,rfl,fun i => Wide.average ht (c.batch i) (b i) ?_⟩
  exact fun r => h _ i (Family.pick i r).property

theorem factor_flat {x : ConeData d 0} (hx : IsColimitVertex d x)
    (ht : flat T) (hb : Compatible b) :
    ∃ f : tip x ⟶ T, ∀ i, gen (leg x i ≫ f) = gen (b i) := by
  obtain ⟨z,hz,h⟩ := realize caps ht hb
  obtain ⟨a,s,t⟩ := Square.initial_edge hx z
  obtain ⟨f,e⟩ := chain_of_edge (X := tip x) (Y := T) a.tip
    ((congrArg ConeData.tip s).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans hz)
  refine ⟨f,fun i => ?_⟩
  obtain ⟨u,l,m⟩ := readPost i s t e
  obtain ⟨v,r,n⟩ := h i
  exact m.symm.trans ((congrArg gen (edge_injective (l.symm.trans r))).trans n)


end GLCFoundations.ApexGlue
