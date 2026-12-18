import GLCWindowDetect
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Windows
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open Simplicial Opposite SimplicialCategory
variable {k : Type u} [Field k] {X Y A B T : Ch k} {I : Type u}
  {t s : SimplexCategoryᵒᵖ} {n m p q : ℕ}
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
variable {J : Type u} [SmallCategory J] {D : J ⥤ Ch k}

open FieldStages (model rigid)

theorem on_model {f g : X ⟶ T} (e : fieldCohomologyModelMap X ≫ f =
    fieldCohomologyModelMap X ≫ g) : gen f = gen g := by
  let a := fieldCohomologyModelProjection X
  let b := fieldCohomologyModelMap X
  have h : gen (a ≫ b) = gen (𝟙 X) :=
    (mappingGen_eq_iff k _ _).mpr ⟨(fieldCohomologyModelHomotopy X).symm⟩
  have r (u : X ⟶ T) : gen (a ≫ b ≫ u) = gen u := by
    rw [← assoc,gen_comp,h,← gen_comp,id_comp]
  exact (r f).symm.trans ((congrArg (fun m => gen (a ≫ m)) e).trans (r g))

variable [IsFiltered J] (c : Comparison D)

def backMap : model (point D) ⟶ model (apex c.source) where
  f := c.sectionMap
  comm' _ _ _ := comp_zero.trans zero_comp.symm

abbrev via := c.map ≫ fieldCohomologyModelProjection (point D) ≫ backMap c

theorem via_leg (j : J) :
    gen (c.legMap j ≫ fieldCohomologyModelProjection (apex c.source)) =
      gen (c.legMap j ≫ via c) := by
  apply on_model
  rw [via,← assoc (c.legMap j) c.map,← assoc _ (fieldCohomologyModelProjection (point D)),
    ← assoc _ _ (backMap c)]
  change reduced (c.legMap j) = reduced (c.legMap j ≫ c.map) ≫ backMap c
  ext1 i
  rw [component,HomologicalComplex.comp_f,component,homologyMap_comp,c.leg_to_map]
  exact (c.section_leg i j).symm

/-- The other inverse law uses a global edge assembled from the
window comparisons, then rigidity on the split model. -/
theorem map_section (i : ℤ) : homologyMap c.map i ≫ c.sectionMap i = 𝟙 _ := by
  have h := detect c (T := model (apex c.source)) (fun _ _ => rfl) (via_leg c)
  obtain ⟨r⟩ := (mappingGen_eq_iff k _ _).mp h
  have e : fieldCohomologyModelMap (apex c.source) ≫ via c =
      fieldCohomologyModelMap (apex c.source) ≫ fieldCohomologyModelProjection (apex c.source) :=
    rigid (fun _ _ => rfl) (fun _ _ => rfl) (r.symm.compLeft _)
  rw [fieldCohomologyModelMap_projection,via,← assoc _ _ (backMap c),
    ← assoc _ _ (backMap c)] at e
  change reduced c.map ≫ backMap c = 𝟙 _ at e
  rw [← component]
  exact congrArg (fun m : model (apex c.source) ⟶ model (apex c.source) => m.f i) e

theorem covered : c.Covered := by
  intro i x
  obtain ⟨j,y,p⟩ := represent D i ((homologyMap c.map i).hom x)
  refine ⟨j,y,?_⟩
  rw [← c.section_leg,ModuleCat.hom_comp,LinearMap.comp_apply,p]
  exact congrArg (fun m => ModuleCat.Hom.hom m x) (map_section c i)

/-- An actual comparison edge from the initial cocone on the window
carries the class, even after prescribing any finite collection of arrows. -/
theorem above (i : ℤ) (x : (apex c.source).homology i) (r : Bounds J) :
    ∃ s ≥ r, c.carried (part s) i x := by
  obtain ⟨j,y,rfl⟩ := covered c i x
  obtain ⟨t,h⟩ := exhaust _ (vertex j)
  exact ⟨r ⊔ t,le_sup_left,c.carried_of_leg j _ (increasing le_sup_right _ h) i y⟩

theorem support : c.WindowSupport := by
  intro i x
  obtain ⟨s,_,h⟩ := above c i x (∅,∅)
  exact ⟨_,_,h⟩

/-- No countability, monomorphism or poset assumption. -/
theorem coherent_colimit (D : J ⥤ Ch k) :
    IsColimitVertex (nerveDiagram D) (canonical D) := by
  obtain ⟨c⟩ := exists_comparison D
  exact c.iff_windowSupport.mpr (support c)

end GLCFoundations.FilteredField.Windows
