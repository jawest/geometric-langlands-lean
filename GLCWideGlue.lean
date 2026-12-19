import GLCWideDetect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Wide
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open Windows (Bounds part increasing flat)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {X Y A B T : Ch k}
  {i j l : J} {K : SSet.{u+1}} {g : shape J ⟶ ambient k}

open Filter
open Windows (Batch)
variable {I : Type u} [SemilatticeSup I] [Nonempty I]

/-- Averaging preserves a fixed homotopy class of edges. Use triangles
with a fixed first edge and a common long edge. -/
theorem average (ht : flat T) (b : Batch I T 0) (f : X ⟶ T)
    (h : ∀ i, ∃ u : X ⟶ T, b.val i = edge u ∧ gen u = gen f) :
    ∃ u : X ⟶ T, b.simplex = edge u ∧ gen u = gen f := by
  have aux (i : I) : ∃ a : (ambient k) _⦋2⦌, (ambient k).δ 2 a = edge (𝟙 X) ∧
      (ambient k).δ 0 a = b.val i ∧ (ambient k).δ 1 a = edge f := by
    obtain ⟨u,e,m⟩ := h i
    have p : gen f = gen (𝟙 X ≫ u) := by rw [id_comp,m]
    obtain ⟨v,s,t⟩ := (homotopy_iff_mappingEdge k _ _).mp ((mappingGen_eq_iff k _ _).mp p)
    rw [e]
    exact ⟨_,withPath_faces (𝟙 X) u v t f s⟩
  choose a l r m using aux
  let c : Batch I T 1 := {
    val := a
    front i j := by rw [Lifting.initial_face]; exact (l i).trans (l j).symm
    last i := (congrArg (fun z => z.obj (edgePoint 1)) (r i)).trans (b.last i) }
  have t : (ambient k).δ 0 c.simplex = b.simplex :=
    (b.reindex ht c (SimplexCategory.δ 0) (Eventually.of_forall fun i => (r i).symm)).symm
  have left := b.on_face (SimplexCategory.δ 1) (Right.point X) (fun i => by
    obtain ⟨u,z,_⟩ := h i; rw [z];exact simplicialNerveVertices.injective rfl)
  have right := b.on_face (SimplexCategory.δ 0) (Right.point T) (fun i => by
    obtain ⟨u,z,_⟩ := h i; rw [z];exact simplicialNerveVertices.injective rfl)
  obtain ⟨u,q⟩ := chain_of_edge b.simplex left right
  have eq := gen_triangle (𝟙 X) u f c.simplex
    ⟨c.on_face _ _ l,t.trans q,c.on_face _ _ m⟩
  rw [← gen_comp,id_comp] at eq
  exact ⟨u,q,eq.symm⟩

structure Family (g : shape J ⟶ ambient k) (T : Ch k) where
  z : ∀ i : Bounds J, ConeData ((part i).ι ≫ g) 0
  endAt : ∀ i, (z i).tip = Right.point T

namespace Family
variable (c : Family g T) {t : SimplexCategoryᵒᵖ}

def pick (x : (shape J).obj t) (r : Bounds J) : {i : Bounds J // x ∈ (part i).obj t} :=
  if h : x ∈ (part r).obj t then ⟨r,h⟩ else ⟨_,(Windows.exhaust t x).choose_spec⟩

abbrev cell (x : (shape J).obj t) (r : Bounds J) :=
  (c.z (pick x r).val).cells.app t ⟨x,(pick x r).property⟩

theorem at_mem (x : (shape J).obj t) (r : Bounds J) (h : x ∈ (part r).obj t) :
    c.cell x r = (c.z r).cells.app t ⟨x,h⟩ :=
  congrArg (fun i : {i : Bounds J // x ∈ (part i).obj t} =>
    (c.z i.val).cells.app t ⟨x,i.property⟩) (show pick x r = ⟨r,h⟩ from dif_pos h)

theorem first (x : (shape J).obj t) (r : Bounds J) :
    (ambient k).map (front t.unop.len 0).op (c.cell x r) = g.app _ x :=
  congrFun (NatTrans.congr_app (c.z (pick x r).val).base t) ⟨x,(pick x r).property⟩

theorem last (x : (shape J).obj t) (r : Bounds J) :
    (ambient k).map (back t.unop.len 0).op (c.cell x r) = Right.point T :=
  (congrFun (NatTrans.congr_app (c.z (pick x r).val).tail t)
    ⟨x,(pick x r).property⟩).trans (c.endAt _)

def batch (x : (shape J).obj t) : Batch (Bounds J) T (0+t.unop.len) where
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
      apply (c.batch ((shape J).map θ x)).reindex ht (c.batch x) (both (Right.arr θ.unop) (𝟙 ⦋0⦌))
      obtain ⟨i,h⟩ := Windows.exhaust t x
      filter_upwards [eventually_ge_atTop i] with j hj
      have p := increasing hj t h
      change c.cell ((shape J).map θ x) j = (mixed (ambient k) 0).map θ (c.cell x j)
      rw [c.at_mem x j p,c.at_mem _ j ((part j).map θ p)]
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

end GLCFoundations.FilteredField.Wide
