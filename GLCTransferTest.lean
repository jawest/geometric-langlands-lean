import GLCTransferImage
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

open HomologicalComplex
open Idem.Rational
open CoherentNerve.Corner

abbrev D := Idem.diagram projection idempotent
abbrev E := under (extended (repeatMap projection))

/-- Read the suspended coefficient from the actual face of the
comparison tetrahedron, transporting the endpoint labels. -/
def SignedFace (a : (ambient ℚ) _⦋2⦌) : Prop :=
  ∃ (l : a.obj (pt (first 2)) = cube)
    (r : a.obj (pt (last 2)) = tel projection),
    Idem.Rational.trace (Right.move l r (trianglePath a)) = -1 ∧
    ¬ ∃ x, (sHom cube (tel projection)).σ 0 x = Right.move l r (trianglePath a)

theorem reads : SignedFace (triangleAt (repeatMap projection) 0) := by
  rw [← Ordinal.on_adjacent]
  exact ⟨Ordinal.src _ _,Ordinal.dst _ _,Idem.Rational.signed,Idem.Rational.moving⟩

theorem full_head {f : cube ⟶ plane} (h : Homotopy f Idem.Rational.split.π) (x : Fin 3 → ℚ) :
    ((H 3).inv ≫ homologyMap f 0 ≫ (H 2).hom).hom x = ![x 0,x 1] := by
  rw [h.homologyMap_eq]
  have v : homologyMap Idem.Rational.split.π 0 ≫ (H 2).hom = (H 3).hom ≫ take :=
    singleObjHomologySelfIso_hom_naturality _ _ take
  rw [v,Iso.inv_hom_id_assoc,← head_eq]
  exact read_head x

theorem regression :
    ∃ (z : ConeData D 0) (f : cube ⟶ plane) (b : E _⦋1⦌),
      IsColimitVertex D z ∧ z.tip = Right.point plane ∧ leg star z = edge f ∧
      (∀ x : Fin 3 → ℚ, ((H 3).inv ≫ homologyMap f 0 ≫ (H 2).hom).hom x = ![x 0,x 1]) ∧
      E.δ 1 b = signed projection ∧ E.δ 0 b = (res projection idempotent).app _ z ∧
      b.tip = edge Idem.Rational.split.project ∧ IsIso (Cylinder.classOf E b) ∧
      SignedFace ((ambient ℚ).δ 3 (b.cells.app _ (generatorAt 0))) ∧
      (∀ i, (ambient ℚ).δ 2 (b.cells.app _ (generatorAt i)) = z.cells.app _ (extra star)) ∧
      Module.finrank ℚ (LinearMap.range (take ≫ pad).hom) = 2 ∧
      (∀ x : Fin 3 → ℚ, x ∈ LinearMap.range (take ≫ pad).hom → x ≠ 0 → onHead.hom x ≠ 0) ∧
      (∀ z : ℚ, onHead.hom ![0,0,z] = 0) := by
  obtain ⟨z,f,b,a,t,l,⟨g⟩,r,s,j,v⟩ := colimit Idem.Rational.split idempotent
  refine ⟨z,f,b,a,t,l,full_head g,r,s,j,v,?_,fun i => (tetrahedra r s i).2,
    rank_two,survives_range,killed⟩
  rw [(tetrahedra r s 0).1]
  exact reads

end GLCFoundations.FieldStages.Weights.Telescope.Idem.Transfer
