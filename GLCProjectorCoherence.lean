import GLCProjectorQuotient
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

/-- The strict model has the coherent colimit with its actual signed
ordinal comparison over the previously constructed chain equivalence. -/
theorem strict_colimit (a : Homotopy (f ≫ f) f) :
    let p := onModel f
    let D := Idem.diagram p (strict_square a)
    let E := under (extended (repeatMap p))
    ∃ (z : ConeData D 0) (b : E _⦋1⦌), IsColimitVertex D z ∧
      z.tip = Right.point (piece f) ∧
      E.δ 1 b = Transfer.signed p ∧ E.δ 0 b = (Transfer.res p (strict_square a)).app _ z ∧
      b.tip = edge (imageEquiv p (strict_square a)).hom ∧ IsIso (Cylinder.classOf E b) := by
  obtain ⟨z,_,b,t,u,_,_,l,r,c,e,_⟩ := Transfer.image (onModel f) (strict_square a)
  exact ⟨z,b,t,u,l,r,c,e⟩

variable (D : shape.{u+1} ⟶ ambient k)
  (e : D.app _ (extra star) = edge f)

theorem base_eq (e : D.app _ (extra star) = edge f) :
    Transfer.leg star (baseCone D) = edge f := (base_value D).trans e

include e in
theorem node : D.app _ star = Right.point X := by
  have w : (ambient k).δ 1 (Transfer.leg star (baseCone D)) = D.app _ star :=
    (namedLeg star (baseCone D)).src_eq
  rw [base_eq D e] at w
  exact w.symm.trans (simplicialNerveVertices.injective rfl)

include e in
/-- Read the square from the supplied coherent diagram itself. -/
theorem square_class : gen (f ≫ f) = gen f := by
  let z := baseCone D
  obtain ⟨l,m,r⟩ := sides star (reach_start z) (reach_end z)
  have w := base_eq D e
  rw [gen_comp]
  exact (gen_triangle f f f ((reach z).cells.app (op ⦋0⦌) star)
    ⟨l.trans w,m.trans w,r.trans w⟩).symm

def coherent_witness (e : D.app _ (extra star) = edge f) : Homotopy (f ≫ f) f :=
  ((mappingGen_eq_iff k _ _).mp (square_class D e)).some

theorem onto_fixed (a : Homotopy (f ≫ f) f) : gen f ≫ gen (onto f) = gen (onto f) := by
  calc
    _ = (gen (onto f) ≫ gen (backTo f)) ≫ gen (onto f) :=
      congrArg (· ≫ gen (onto f)) (nerve_split a).1.symm
    _ = _ := by rw [assoc,(nerve_split a).2,comp_id]

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Projector
