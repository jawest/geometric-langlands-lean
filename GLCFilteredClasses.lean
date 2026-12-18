import GLCFilteredCycles
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] [IsFiltered J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}

variable (D) (n : ℤ)
abbrev H (k : Type u) [Field k] (n : ℤ) := homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) n
abbrev point := colimit D
abbrev leg (j : J) := colimit.ι D j

def classes : IsColimit ((H (k := k) n).mapCocone (colimit.cocone D)) :=
  (colimit.isColimit (D ⋙ H k n)).ofIsoColimit
    (Cocones.ext (moduleFilteredHomologyIso D n).symm (by
      intro j
      change colimit.ι (D ⋙ H k n) j ≫ (colimitHomologyIso D n).inv = homologyMap (leg D j) n
      rw [← colimitHomologyIso_ι D n j,assoc,Iso.hom_inv_id,comp_id]))

theorem represent (x : (point D).homology n) :
    ∃ j, ∃ y, (homologyMap (leg D j) n).hom y = x :=
  Types.jointly_surjective_of_isColimit (erase (classes D n)) x

theorem meet {i j : J} (x : (D.obj i).homology n) (y : (D.obj j).homology n) :
    (homologyMap (leg D i) n).hom x = (homologyMap (leg D j) n).hom y ↔
    ∃ l, ∃ (f : i ⟶ l) (g : j ⟶ l),
      (homologyMap (D.map f) n).hom x = (homologyMap (D.map g) n).hom y :=
  Types.FilteredColimit.isColimit_eq_iff _ (erase (classes D n)) (i := i) (j := j)
    (xi := x) (xj := y)

theorem same {i : J} (x y : (D.obj i).homology n) :
    (homologyMap (leg D i) n).hom x = (homologyMap (leg D i) n).hom y ↔
    ∃ l, ∃ f : i ⟶ l, (homologyMap (D.map f) n).hom x = (homologyMap (D.map f) n).hom y :=
  Types.FilteredColimit.isColimit_eq_iff' (erase (classes D n)) (i := i) x y

theorem dies {i : J} (x : (D.obj i).homology n) :
    (homologyMap (leg D i) n).hom x = 0 ↔
    ∃ l, ∃ f : i ⟶ l, (homologyMap (D.map f) n).hom x = 0 := by
  simpa only [map_zero] using same D n (i := i) x 0

end GLCFoundations.FilteredField
