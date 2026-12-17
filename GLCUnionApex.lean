import GLCUnionTransfer
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
open scoped Classical
open Span.Under (D Dmap drop D_face Fan)
open Lifting (BeforeLast)
variable {S K X Y : SSet.{u}} {n m : ℕ} {t s : SimplexCategoryᵒᵖ}

open scoped FieldStages.Weights
open FieldStages.Weights (ambient Ch)
open FieldStages.Weights.Telescope (naturals inclusion extended sequence telescope)
open SimplicialCategory
variable {k : Type u} [Field k] {L : SSet.{u+1}} {R : Tower L} {g : L ⟶ ambient k}

namespace Steps
open FieldStages.Weights.Telescope
variable (G : Steps R g)

abbrev obj (i : ℕ) : Ch k := simplicialNerveVertices (G.x i).tip

theorem start_obj (i : ℕ) : (G.edgeAt i).obj (edgePoint 0) = G.obj i :=
  congrArg (fun z => simplicialNerveVertices (C := Ch k) z) (congrArg ConeData.tip (G.start i))

theorem end_obj (i : ℕ) : (G.edgeAt i).obj (edgePoint 1) = G.obj (i+1) :=
  congrArg (fun z => simplicialNerveVertices (C := Ch k) z) (congrArg ConeData.tip (G.finish i))

def change (i : ℕ) : G.obj i ⟶ G.obj (i+1) :=
  eqToHom (G.start_obj i).symm ≫ arrow (G.edgeAt i) ≫ eqToHom (G.end_obj i)

theorem edge_change (i : ℕ) : edge (G.change i) = G.edgeAt i :=
  (Coherent.edge_cast (G.start_obj i) (G.end_obj i) (arrow (G.edgeAt i))).trans (edge_arrow _)

/-- Coherent ordinal diagram with the selected apex edges. -/
def apices : naturals ⟶ ambient k := extended G.change

theorem on_spine : inclusion ≫ G.apices = G.seq := by
  refine (restriction _).trans ?_
  apply spine_ext
  intro i
  unfold seq
  rw [sequence_gen,assemble_gen,edge_change]

theorem apex_colimit :
    ∃ z : Witness G 0, IsColimitVertex g (G.toUnion.app (op ⦋0⦌) z) ∧
      (G.toUnion.app (op ⦋0⦌) z).tip = Right.point (telescope G.change) ∧
      ∀ i, (z.tile i).tip = triangleAt G.change i := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  obtain ⟨z,e,h,p⟩ := G.from_ordinal _ (Ordinal.universal G.change) G.on_spine
  refine ⟨z,h,p.trans (Ordinal.tip_eq _),fun i => ?_⟩
  exact (raw_assemble z i).symm.trans
    ((congrArg (fun x => raw x i) e).trans (Ordinal.same_triangle G.change i))

end Steps

theorem union_colimit (T : Tower L) (d : L ⟶ ambient k)
    (h : ∀ i, HasColimit (T.part d i)) : HasColimit d := by
  obtain ⟨F⟩ := T.steps d h
  obtain ⟨z,hz,_⟩ := F.apex_colimit
  exact ⟨_,hz⟩

def skeleta (L : SSet.{u+1}) : Tower L where
  dom := Layer.below L
  mono := by
    intro i j le
    rintro t z ⟨m,lt,h⟩
    exact ⟨m,lt.trans_le le,h⟩
  exhaust t x := ⟨t.unop.len+1,Layer.through L _ (Nat.lt_succ_self t.unop.len) x⟩

/-- Coherent colimits in all dimensions, with one small type of
nondegenerate cell labels per degree. -/
theorem small_colimit (d : L ⟶ ambient k) (size : ∀ i, Small.{u} (L.nonDegenerate i)) :
    HasColimit d :=
  (skeleta L).union_colimit d (fun i => Layer.skeleton_colimit d i (fun j _ => size j))

end GLCFoundations.CoherentNerve.Cocones.Assembly.Union.Tower
