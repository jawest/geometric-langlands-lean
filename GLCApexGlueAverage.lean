import GLCApexGlueSize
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

open Filter
variable [Small.{u} (Rungs.Cell K)]

/-- Average actual coherent cone simplices on finite subcomplexes.
The common target has zero differential. No compatibility of the
chosen cone representatives outside each finite piece is used. -/
structure Family (g : K ⟶ ambient k) (T : Ch k) where
  z : ∀ i : Slots K, ConeData ((panel i).ι ≫ g) 0
  endAt : ∀ i, (z i).tip = Right.point T

namespace Family
variable {g : K ⟶ ambient k} (c : Family g T) {t : SimplexCategoryᵒᵖ}

def pick (x : K.obj t) (r : Slots K) : {i : Slots K // x ∈ (panel i).obj t} :=
  if h : x ∈ (panel r).obj t then ⟨r,h⟩ else ⟨_,(covers t x).choose_spec⟩

abbrev cell (x : K.obj t) (r : Slots K) :=
  (c.z (pick x r).val).cells.app t ⟨x,(pick x r).property⟩

theorem at_mem (x : K.obj t) (r : Slots K) (h : x ∈ (panel r).obj t) :
    c.cell x r = (c.z r).cells.app t ⟨x,h⟩ :=
  congrArg (fun i : {i : Slots K // x ∈ (panel i).obj t} =>
    (c.z i.val).cells.app t ⟨x,i.property⟩) (show pick x r = ⟨r,h⟩ from dif_pos h)

theorem first (x : K.obj t) (r : Slots K) :
    (ambient k).map (front t.unop.len 0).op (c.cell x r) = g.app _ x :=
  congrFun (NatTrans.congr_app (c.z (pick x r).val).base t) ⟨x,(pick x r).property⟩

theorem last (x : K.obj t) (r : Slots K) :
    (ambient k).map (back t.unop.len 0).op (c.cell x r) = Right.point T :=
  (congrFun (NatTrans.congr_app (c.z (pick x r).val).tail t)
    ⟨x,(pick x r).property⟩).trans (c.endAt _)

def batch (x : K.obj t) : Batch (Slots K) T (0+t.unop.len) where
  val := c.cell x
  front r s := by
    let a : ⦋0+t.unop.len⦌ ⟶ ⦋t.unop.len⦌ := eqToHom (by rw [zero_add])
    have q : a ≫ front t.unop.len 0 = Right.initial (0+t.unop.len) := by
      let n := t.unop.len
      have e : 0+n = n := zero_add n
      have l (n m : ℕ) (h : n = m) (j : Idx n) :
          (val (eqToHom (show ⦋n⦌ = ⦋m⦌ by rw [h])) j).val = j.val := by
        subst m; rfl
      ext j : 3
      exact Fin.ext (l _ _ e j)
    rw [← q,op_comp,FunctorToTypes.map_comp_apply,FunctorToTypes.map_comp_apply,c.first,c.first]
  last r := by
    have e : Right.act (back t.unop.len 0) (ULift.up (0 : Fin 1)) = Right.endPt.{u} (0+t.unop.len) := by
      apply ULift.ext
      apply Fin.ext
      change t.unop.len + 1 + 0 = 0+t.unop.len+1
      omega
    rw [← e]
    exact congrArg (fun v => v.obj (CoherentNerve.Corner.pt (ULift.up (0 : Fin 1)))) (c.last x r)

def glue (ht : flat T) : ConeData g 0 where
  tip := Right.point T
  cells := {
    app _ x := (c.batch x).simplex
    naturality := by
      intro t s θ
      funext x
      apply (c.batch (K.map θ x)).reindex ht (c.batch x) (both (Right.arr θ.unop) (𝟙 ⦋0⦌))
      obtain ⟨i,h⟩ := covers t x
      filter_upwards [eventually_ge_atTop i] with j hj
      have p := nested hj t h
      change c.cell (K.map θ x) j = (mixed (ambient k) 0).map θ (c.cell x j)
      rw [c.at_mem x j p,c.at_mem _ j ((panel j).map θ p)]
      exact congrFun ((c.z j).cells.naturality θ) ⟨x,p⟩ }
  base := by
    apply NatTrans.ext
    funext t x
    exact (c.batch x).on_face (front t.unop.len 0) _ (c.first x)
  tail := by
    apply NatTrans.ext
    funext t x
    exact (c.batch x).on_face (back t.unop.len 0) _ (c.last x)

end Family

end GLCFoundations.ApexGlue
