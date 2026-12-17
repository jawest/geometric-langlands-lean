import GLCProjectorCoherence
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open SimplicialCategory HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open PerfectNerve (Good)
variable {k : Type u} [Field k] {X Y : Ch k} {f : X ⟶ X}

open Transfer
variable (D : shape.{u+1} ⟶ ambient k) (e : D.app _ (extra star) = edge f)

theorem stable_model (a : Homotopy (f ≫ f) f) {g : X ⟶ piece f}
    (r : gen g = gen (onto f)) : Model (edge f) (edge g) := by
  refine ⟨_,_,qedge f,qedge g,rfl,rfl,?_⟩
  change SplitsAt (gen f) (gen g)
  rw [r]
  exact ⟨gen (backTo f),nerve_split a⟩

include e in
/-- Starting with all simplices of D, lift the projection to a morphism
of cocones. The mixed triangle determines the class of the leg. -/
theorem lift_projection :
    ∃ (z : ConeData D 0) (g : X ⟶ piece f), z.tip = Right.point (piece f) ∧
      Transfer.leg star z = edge g ∧ gen g = gen (onto f) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  obtain ⟨b,i,r⟩ := Assembly.lift_edge (Assembly.target_lifts D) (baseCone D) (edge (onto f))
    ((show (ambient k).δ 1 (edge (onto f)) = Right.point X from
      simplicialNerveVertices.injective rfl).trans (node D e).symm)
  let z := (under D).δ 0 b
  have j : z.tip = Right.point (piece f) :=
    (congrArg ((ambient k).δ 0) r).trans (simplicialNerveVertices.injective rfl)
  have l : (ambient k).δ 1 (Transfer.leg star z) = Right.point X :=
    (show (ambient k).δ 1 (Transfer.leg star z) = D.app _ star from
      (namedLeg star z).src_eq).trans (node D e)
  obtain ⟨g,u⟩ := chain_of_edge _ l
    ((show (ambient k).δ 0 (Transfer.leg star z) = z.tip from (namedLeg star z).tgt_eq).trans j)
  obtain ⟨t,w,v⟩ := sides star (a := b) i (show (under D).δ 0 b = z from rfl)
  have eq := gen_triangle f (onto f) g (b.cells.app (op ⦋0⦌) star)
    ⟨t.trans (base_eq D e),w.trans r,v.trans u⟩
  exact ⟨z,g,j,u,eq.trans (onto_fixed (coherent_witness D e))⟩

include e in
/-- A colimit for the supplied diagram with the same apex as the
strict model. This consumes all coherences of D. -/
theorem supplied :
    ∃ (z : ConeData D 0) (g : X ⟶ piece f), IsColimitVertex D z ∧
      z.tip = Right.point (piece f) ∧ Transfer.leg star z = edge g ∧
      Nonempty (Homotopy g (onto f)) := by
  obtain ⟨z,g,j,u,r⟩ := lift_projection D e
  obtain ⟨x,hx⟩ := full_exists D
  refine ⟨z,g,universal_of_model star hx (full_model hx) ?_,j,u,
    (mappingGen_eq_iff k _ _).mp r⟩
  rw [e,u]
  exact stable_model (coherent_witness D e) r

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
