import GLCFilteredComparison
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J]
variable {X Y A B : Ch k} {D : J ⥤ Ch k} {t : Cocone D}
open Simplicial Opposite SimplicialCategory
open CoherentNerve CoherentNerve.Cocones
variable {n m : ℕ}

open FieldStages.Weights.Telescope.Idem

namespace Comparison
variable (c : Comparison D)

def Covered : Prop := ∀ n (x : (apex c.source).homology n),
  ∃ j, ∃ y, (homologyMap (c.legMap j) n).hom y = x

def fromLegs (n : ℤ) : Cocone (D ⋙ H k n) where
  pt := (apex c.source).homology n
  ι := {
    app j := homologyMap (c.legMap j) n
    naturality := by
      intro i j f
      change homologyMap (D.map f) n ≫ homologyMap (c.legMap j) n = _ ≫ 𝟙 _
      rw [← homologyMap_comp,comp_id,← (c.leg_triangle f).some.homologyMap_eq] }

variable [IsFiltered J]
def sectionMap (n : ℤ) : (point D).homology n ⟶ (apex c.source).homology n :=
  (classes D n).desc (c.fromLegs n)

theorem section_leg (n : ℤ) (j : J) :
    homologyMap (leg D j) n ≫ c.sectionMap n = homologyMap (c.legMap j) n :=
  (classes D n).fac (c.fromLegs n) j

theorem section_map (n : ℤ) : c.sectionMap n ≫ homologyMap c.map n = 𝟙 _ := by
  apply (classes D n).hom_ext
  intro j
  change homologyMap (leg D j) n ≫ _ = homologyMap (leg D j) n ≫ 𝟙 _
  rw [← assoc,section_leg,leg_to_map,comp_id]

theorem onto (n : ℤ) : Function.Surjective (homologyMap c.map n).hom := by
  intro x
  exact ⟨(c.sectionMap n).hom x,congrArg (fun f => ModuleCat.Hom.hom f x) (c.section_map n)⟩

theorem detect (h : c.Covered) (n : ℤ) (x : (apex c.source).homology n)
    (hx : (homologyMap c.map n).hom x = 0) : x = 0 := by
  obtain ⟨j,y,rfl⟩ := h n x
  change (homologyMap (c.legMap j) n ≫ homologyMap c.map n).hom y = 0 at hx
  rw [leg_to_map] at hx
  obtain ⟨l,f,e⟩ := (dies D n (i := j) y).mp hx
  rw [(c.leg_triangle f).some.homologyMap_eq,homologyMap_comp]
  change (homologyMap (c.legMap l) n).hom ((homologyMap (D.map f) n).hom y) = 0
  rw [e,map_zero]

include c in
theorem iff_covered :
    IsColimitVertex (nerveDiagram D) (canonical D) ↔ c.Covered := by
  have e := Transfer.criterion c.initial c.start c.finish
  rw [c.tip,Square.apex_quasiIso k,arrow_edge] at e
  rw [e,quasiIso_iff]
  constructor
  · intro h n x
    haveI := (quasiIsoAt_iff_isIso_homologyMap _ _).mp (h n)
    obtain ⟨j,y,u⟩ := represent D n ((homologyMap c.map n).hom x)
    refine ⟨j,y,(ModuleCat.mono_iff_injective (homologyMap c.map n)).mp inferInstance ?_⟩
    change (homologyMap (c.legMap j) n ≫ homologyMap c.map n).hom y = _
    rw [leg_to_map,u]
  intro h n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  haveI : Epi (homologyMap c.map n) := (ModuleCat.epi_iff_surjective _).mpr (c.onto n)
  haveI : Mono (homologyMap c.map n) := (ModuleCat.mono_iff_injective _).mpr
    (fun x y t => sub_eq_zero.mp (c.detect h n (x-y) (by rw [map_sub,t,sub_self])))
  exact isIso_of_mono_of_epi _
end Comparison

end GLCFoundations.FilteredField
