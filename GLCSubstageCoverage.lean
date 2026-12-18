import GLCSubstageTriangles
import GLCSubstageRelation
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FiniteSubcomplex
open scoped Classical
open FieldStages.Weights (Ch)
variable {k : Type u} [Field k] {X Y A : Ch k}
open scoped FieldStages.Weights
open FieldStages.Weights (ambient)
open CoherentNerve CoherentNerve.Cocones
open Simplicial Opposite SimplicialCategory
open Poset (shape vertex)

namespace Comparison
variable (c : Comparison X)

/-- This condition is about the independently existing coherent
colimit, whose apex need not be definitionally X. -/
def Covered : Prop := ∀ i (x : (apex c.source).homology i), ∃ S : Stage X,
  ∃ y, (homologyMap (c.legMap S) i).hom y = x

theorem detect (h : c.Covered) (i : ℤ) (x : (apex c.source).homology i)
    (hx : (homologyMap c.map i).hom x = 0) : x = 0 := by
  obtain ⟨S,y,rfl⟩ := h i x
  change (homologyMap (c.legMap S) i ≫ homologyMap c.map i).hom y = 0 at hx
  rw [leg_to_map] at hx
  obtain ⟨T,e,u⟩ := eventual_zero i y hx
  rw [(c.leg_triangle e).some.homologyMap_eq,homologyMap_comp]
  change (homologyMap (c.legMap T) i).hom ((homologyMap (incl e) i).hom y) = 0
  rw [u,map_zero]

/-- Exact outstanding condition for the canonical union to be initial. -/
theorem iff_covered : IsColimitVertex (nerveDiagram X) (canonical X) ↔ c.Covered := by
  rw [c.criterion]
  constructor
  · intro h i x
    obtain ⟨S,y,u⟩ := class_factor X i ((homologyMap c.map i).hom x)
    refine ⟨S,y,h i ?_⟩
    change (homologyMap (c.legMap S) i ≫ homologyMap c.map i).hom y = _
    rw [leg_to_map,u]
  intro h i x y e
  exact sub_eq_zero.mp (c.detect h i (x-y) (by rw [map_sub,e,sub_self]))

end Comparison

end GLCFoundations.FiniteSubcomplex
