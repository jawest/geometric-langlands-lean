import GLCRepCompact
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Presentation
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule PathExtension EndpointPath
open Cocones.Assembly Transport
variable {k : Type u} [Field k] (X : Ch k) {A B : Ch k} {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
open CategoryTheory.Category
open Mapping (maps Space total leg erasedColimit erased compareMap)
open ConeTrack (rightMaps rightIso)
variable (A : Ch k)

variable {A}
def inverse (a : PerfectNerve.Good A) : rightMaps k X A ⟶ families X A :=
  (rightIso k X A).hom ≫ Right.model.{u,u+1}.map (undoApex X a)

/-- Both composites admit a single simplicial cylinder from the identity. -/
theorem compactness (a : PerfectNerve.Good A) :
    (∃ H : families X A ⊗ I ⟶ families X A,
      endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = induced X A ≫ inverse X a) ∧
    (∃ K : rightMaps k X A ⊗ I ⟶ rightMaps k X A,
      endpoint _ 0 ≫ K = 𝟙 _ ∧ endpoint _ 1 ≫ K = inverse X a ≫ induced X A) := by
  obtain ⟨⟨U,l,r⟩,⟨V,g,h⟩⟩ := apex_equivalence X a
  let e := rightIso k X A
  refine ⟨⟨Right.time _ ≫ Right.model.map U,?_,?_⟩,
    ⟨(e.hom ▷ I) ≫ Right.time _ ≫ Right.model.map V ≫ e.inv,?_,?_⟩⟩
  · rw [← assoc,time_endpoint,← Right.model.map_comp,l,Right.model.map_id]
  · rw [← assoc,time_endpoint,← Right.model.map_comp,r,Right.model.map_comp,induced,inverse,
      assoc,Iso.inv_hom_id_assoc]
  · rw [← assoc,show endpoint _ 0 ≫ (e.hom ▷ I) = e.hom ≫ endpoint _ 0 from rfl,
      assoc,← assoc (endpoint _ _),time_endpoint,← assoc (Right.model.map _),
      ← Right.model.map_comp,g,Right.model.map_id,id_comp,Iso.hom_inv_id]
  rw [← assoc,show endpoint _ 1 ≫ (e.hom ▷ I) = e.hom ≫ endpoint _ 1 from rfl,
    assoc,← assoc (endpoint _ _),time_endpoint,← assoc (Right.model.map _),
    ← Right.model.map_comp,h,Right.model.map_comp,assoc (Right.model.map _),
    induced,inverse,assoc]

/-- The coherent colimit in the field-complex nerve and the ordinary filtered
colimit in simplicial sets are separate assertions. -/
theorem compact_presentation (a : PerfectNerve.Good A) :
    IsColimitVertex (strictStages X) (apex X).val ∧
    Nonempty (IsColimit (familyCocone X A)) ∧
    (∀ b, (familyCocone X A).ι.app b ≫ induced X A =
      Right.whisker (𝟙 A) ((FieldStages.comparison X).ι.app b)) ∧
    (∃ H : families X A ⊗ I ⟶ families X A,
      endpoint _ 0 ≫ H = 𝟙 _ ∧ endpoint _ 1 ≫ H = induced X A ≫ inverse X a) ∧
    (∃ K : rightMaps k X A ⊗ I ⟶ rightMaps k X A,
      endpoint _ 0 ≫ K = 𝟙 _ ∧ endpoint _ 1 ≫ K = inverse X a ≫ induced X A) :=
  ⟨(presentation X).2.2.2,⟨familyColimit X A⟩,prescribed X A,compactness X a⟩

end GLCFoundations.FieldStages.Weights.Presentation
