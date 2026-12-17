import GLCRepSupport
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

/-- Strict postcomposition, on the actual right mapping spaces. -/
def outgoing : Ch k ⥤ SSet.{u+1} where
  obj Y := rightMaps k Y A
  map {Y Z} f := (rightIso k Y A).hom ≫
    Right.model.{u,u+1}.map (((maps A) ⋙ forgetToSSet k).map f) ≫ (rightIso k Z A).inv
  map_id Y := by
    rw [((maps A) ⋙ forgetToSSet k).map_id]
    exact (rightIso k Y A).hom_inv_id
  map_comp {Y Z W} f g := by
    rw [((maps A) ⋙ forgetToSSet k).map_comp,Right.model.map_comp]
    simp only [assoc,Iso.inv_hom_id_assoc]

theorem whiskering {Y Z : Ch k} (f : Y ⟶ Z) :
    (outgoing A).map f = Right.whisker (𝟙 A) f := by
  rw [← FiberCone.rightPush_whisker k A f,FiberCone.rightPush,← Mapping.maps_push]
  rfl

abbrev diagram := stages X ⋙ outgoing A
abbrev families := Right.model.{u,u+1}.obj (unionSpace X A)
abbrev identify (b : Finset (vectors X)) := rightIso k ((stages X).obj b) A
abbrev embedAt (b : Finset (vectors X)) : (diagram X A).obj b ⟶ families X A :=
  (identify X A b).hom ≫ Right.model.{u,u+1}.map (put X A b)
abbrev projectAt (b : Finset (vectors X)) : families X A ⟶ (diagram X A).obj b :=
  Right.model.{u,u+1}.map (takeAt X A b) ≫ (identify X A b).inv

theorem retract_at (b : Finset (vectors X)) :
    embedAt X A b ≫ projectAt X A b = 𝟙 _ := by
  rw [embedAt,projectAt,assoc,← assoc (Right.model.{u,u+1}.map _),← CategoryTheory.Functor.map_comp,
    put_take,CategoryTheory.Functor.map_id,id_comp,Iso.hom_inv_id]

theorem compatible {a b : Finset (vectors X)} (f : a ⟶ b) :
    (diagram X A).map f ≫ embedAt X A b = embedAt X A a := by
  change ((identify X A a).hom ≫ Right.model.{u,u+1}.map ((D X A).map f) ≫ (identify X A b).inv) ≫
    ((identify X A b).hom ≫ _) = _
  rw [assoc,assoc,Iso.inv_hom_id_assoc,← CategoryTheory.Functor.map_comp,step]

def familyCocone : Cocone (diagram X A) where
  pt := families X A
  ι := { app := embedAt X A
         naturality := fun _ _ f => (compatible X A f).trans (comp_id _).symm }

theorem family_support (z : (families X A).obj t) :
    ∃ b, (projectAt X A b ≫ embedAt X A b).app t z = z := by
  obtain ⟨b,h⟩ := flags_supported X A (n := t.unop.len) z.down
  refine ⟨b,?_⟩
  rw [projectAt,embedAt,assoc,Iso.inv_hom_id_assoc]
  exact ULift.ext _ _ h

end GLCFoundations.FieldStages.Weights.Presentation
