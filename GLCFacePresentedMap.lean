import GLCFaceConcreteRecovery

open CategoryTheory
namespace GLCFacePresentedMap
open GLCSimplexFaces GLCAmitsurCohomologyRows GLCAmitsurTotalNaturality GLCFaceConcreteRecovery
universe u
set_option autoImplicit false
set_option warningAsError true
noncomputable section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable {D E : Diagram A B} (S : FacesModel D) (R : FacesModel E) (f : D ⟶ E)

theorem eq_level (i : Faces) : level i.obj.len = i := by
  cases i with
  | mk x => induction x using SimplexCategory.rec; rfl

def app (i : Faces) : S.X.obj i ⟶ R.X.obj i :=
  eqToHom (congrArg S.X.obj (eq_level i).symm) ≫
    (S.identify i.obj.len).inv ≫ f.comp i.obj.len ≫
      (R.identify i.obj.len).hom ≫ eqToHom (congrArg R.X.obj (eq_level i))

theorem app_level (p : ℕ) :
    app S R f (level p) = (S.identify p).inv ≫ f.comp p ≫ (R.identify p).hom := by
  unfold app
  simp only [show eq_level (level p) = rfl from Subsingleton.elim _ _, eqToHom_refl,
    Category.comp_id, Category.id_comp]
  rfl

/-- Every strict morphism between two presented diagrams induces a
compatible transformation, even if their presentations were chosen separately. -/
def presentedMap : S.X ⟶ R.X :=
  natTransOfFaces (app S R f) (by
    intro p i
    rw [app_level, app_level]
    simp only [← Category.assoc]
    rw [face_comm_inv S]
    simp only [Category.assoc]
    rw [reassoc_of% (f.face_comm p i), R.face_comm])

theorem presentedMap_compat (p : ℕ) :
    f.comp p ≫ (R.identify p).hom = (S.identify p).hom ≫ (presentedMap S R f).app (level p) := by
  change _ = _ ≫ app S R f (level p)
  rw [app_level, Iso.hom_inv_id_assoc]

end
end GLCFacePresentedMap
