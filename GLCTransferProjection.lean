import GLCTransferRestriction
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
variable {k : Type u} [Field k] {X Y : Ch k} {p : X ⟶ X}
variable {n m : ℕ} {S K : SSet.{u}}
open Span.Under hiding under target

variable {h : p ≫ p = p}

theorem chain_of_edge (a : (ambient k) _⦋1⦌)
    (l : (ambient k).δ 1 a = Right.point X) (r : (ambient k).δ 0 a = Right.point Y) :
    ∃ u : X ⟶ Y, a = edge u := by
  have i : a.obj (edgePoint 0) = X := congrArg (fun z => simplicialNerveVertices (C := Ch k) z) l
  have j : a.obj (edgePoint 1) = Y := congrArg (fun z => simplicialNerveVertices (C := Ch k) z) r
  exact ⟨_,((Coherent.edge_cast i j (CoherentNerve.arrow a)).trans (edge_arrow a)).symm⟩

theorem base_leg (p : X ⟶ X) (h : p ≫ p = p) :
    leg star (baseCone (diagram p h)) = edge p :=
  (base_value _).trans (extra_edge p h)

variable (s : Splitting p Y)

/-- Lift the projection from the appended cocone. The resulting
coherent leg is represented by a chain map homotopic to π. -/
theorem projection_cone (s : Splitting p Y) :
    ∃ (z : ConeData (diagram p h) 0) (f : X ⟶ Y),
      z.tip = Right.point Y ∧ leg star z = edge f ∧ gen f = gen s.π := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  let D := diagram p h
  obtain ⟨a,i,g⟩ := Assembly.lift_edge (Assembly.target_lifts D) (baseCone D) (edge s.π)
    (simplicialNerveVertices.injective rfl)
  let z := (under D).δ 0 a
  have j : z.tip = Right.point Y :=
    (congrArg ((ambient k).δ 0) g).trans (simplicialNerveVertices.injective rfl)
  have l : (ambient k).δ 1 (leg star z) = Right.point X :=
    (show (ambient k).δ 1 (leg star z) = D.app _ star from (namedLeg star z).src_eq).trans
      (simplicialNerveVertices.injective rfl)
  obtain ⟨f,u⟩ := chain_of_edge _ l
    ((show (ambient k).δ 0 (leg star z) = z.tip from (namedLeg star z).tgt_eq).trans j)
  obtain ⟨t,w,v⟩ := sides star (a := a) i (show (under D).δ 0 a = z from rfl)
  have eq := gen_triangle p s.π f (a.cells.app (op ⦋0⦌) star)
    ⟨t.trans (base_leg _ _),w.trans g,v.trans u⟩
  rw [← gen_comp,s.stable] at eq
  exact ⟨z,f,j,u,eq⟩

theorem projection_model {f : X ⟶ Y} (hf : gen f = gen s.π) :
    Model (edge p) (edge f) := by
  refine ⟨_,_,qedge p,qedge f,rfl,rfl,?_⟩
  change SplitsAt (gen p) (gen f)
  rw [hf]
  exact ⟨gen s.ι,by rw [← gen_comp,s.proj],by rw [← gen_comp,s.section_eq,gen_id]⟩

theorem image_colimit (s : Splitting p Y) :
    ∃ (z : ConeData (diagram p h) 0) (f : X ⟶ Y), IsColimitVertex (diagram p h) z ∧
      z.tip = Right.point Y ∧ leg star z = edge f ∧ gen f = gen s.π := by
  obtain ⟨z,f,j,u,v⟩ := projection_cone (h := h) s
  refine ⟨z,f,(transfer z).mpr ?_,j,u,v⟩
  apply universal_of_model zeroIndex (Ordinal.universal _) (signed_model p h)
  rw [res_leg,u]
  exact projection_model s v

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
