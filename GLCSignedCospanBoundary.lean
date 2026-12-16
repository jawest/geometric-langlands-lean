import GLCSquareField

/-! # Read both ordinary spans from any square, retaining its two coherent triangles -/
open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.SignedCospan
open CoherentNerve

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]

theorem transport_start {X X' Y : C} (h : X = X') (f : X' ⟶ Y) :
    edge (eqToHom h ≫ f) = edge f := by
  subst X'
  rw [eqToHom_refl, Category.id_comp]

theorem transport_end {X Y Y' : C} (h : Y = Y') (g : X ⟶ Y) :
    edge (g ≫ eqToHom h) = edge g := by
  subst Y'
  rw [eqToHom_refl, Category.comp_id]

theorem boundary (Q : Square.Diagram (SimplicialNerve C)) :
    ∃ (X A B Y : C) (f : X ⟶ A) (g : X ⟶ B) (i : A ⟶ Y) (j : B ⟶ Y),
      Square.Starts Q (edge f) (edge g) ∧ Square.Ends Q (edge i) (edge j) := by
  let l := Square.lo Q
  let r := Square.hi Q
  have h : l.obj (ULift.up 0) = r.obj (ULift.up 0) :=
    congrArg (fun e : (SimplicialNerve C) _⦋1⦌ => e.obj (edgePoint 0)) (Square.diagonal Q)
  have e : l.obj (ULift.up 2) = r.obj (ULift.up 2) :=
    congrArg (fun e : (SimplicialNerve C) _⦋1⦌ => e.obj (edgePoint 1)) (Square.diagonal Q)
  refine ⟨_,_,_,_,short01 l,eqToHom h ≫ short01 r,short12 l,short12 r ≫ eqToHom e.symm,
    ⟨(edge_arrow _).symm,?_⟩,⟨(edge_arrow _).symm,?_⟩⟩
  · rw [transport_start]
    exact (edge_arrow _).symm
  rw [transport_end]
  exact (edge_arrow _).symm

end GLCFoundations.SignedCospan
