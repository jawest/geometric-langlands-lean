import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
Inducing monoidal structures from an explicit tensor, and the braided inverse of an equivalence.
-/

open CategoryTheory MonoidalCategory
namespace GLCInducePointwise
noncomputable section
universe u v w z

set_option autoImplicit false
set_option warningAsError true

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type w} [Category.{z} D]
  (F : D ⥤ C) (hF : F.FullyFaithful) (P : D × D ⥤ D)
  (c : (F.prod F) ⋙ CategoryTheory.MonoidalCategory.tensor C ≅ P ⋙ F)
  (unit : D) (e : 𝟙_ C ≅ F.obj unit)

def tensorAt (X Y : D) : F.obj X ⊗ F.obj Y ≅ F.obj (P.obj (X, Y)) :=
  c.app (X, Y)

theorem tensorAt_map {X Y U V : D} (f : X ⟶ U) (g : Y ⟶ V) :
    F.map (P.map (show (X,Y) ⟶ (U,V) from (f, g))) =
      (tensorAt F P c X Y).inv ≫ (MonoidalCategoryStruct.tensorHom (F.map f) (F.map g)) ≫ (tensorAt F P c U V).hom := by
  have h := c.hom.naturality (show (X,Y) ⟶ (U,V) from (f,g))
  change (MonoidalCategoryStruct.tensorHom (F.map f) (F.map g)) ≫ (tensorAt F P c U V).hom =
    (tensorAt F P c X Y).hom ≫ F.map (P.map (show (X,Y) ⟶ (U,V) from (f,g))) at h
  rw [h, Iso.inv_hom_id_assoc]

/-- Use precisely the supplied pointwise tensor and arrow maps. The remaining
constraints are the fully faithful preimages of the old coherence maps. -/
def operations : MonoidalCategoryStruct D where
  tensorObj X Y := P.obj (X, Y)
  tensorHom f g := P.map (f, g)
  whiskerLeft X _ _ f := P.map (𝟙 X, f)
  whiskerRight f Y := P.map (f, 𝟙 Y)
  tensorUnit := unit
  associator X Y Z := hF.preimageIso
    (((tensorAt F P c (P.obj (X,Y)) Z).symm ≪≫
      ((tensorAt F P c X Y).symm ⊗ Iso.refl _)) ≪≫
      α_ (F.obj X) (F.obj Y) (F.obj Z) ≪≫
      ((Iso.refl _ ⊗ tensorAt F P c Y Z) ≪≫ tensorAt F P c X (P.obj (Y,Z))))
  leftUnitor X := hF.preimageIso
    (((tensorAt F P c unit X).symm ≪≫ (e.symm ⊗ Iso.refl _)) ≪≫ λ_ (F.obj X))
  rightUnitor X := hF.preimageIso
    (((tensorAt F P c X unit).symm ≪≫ (Iso.refl _ ⊗ e.symm)) ≪≫ ρ_ (F.obj X))

def data :
    letI : MonoidalCategoryStruct D := operations F hF P c unit e
    Monoidal.InducingFunctorData F := by
  letI : MonoidalCategoryStruct D := operations F hF P c unit e
  refine { μIso := tensorAt F P c
           εIso := e
           whiskerLeft_eq := ?_
           whiskerRight_eq := ?_
           tensorHom_eq := ?_
           associator_eq := ?_
           leftUnitor_eq := ?_
           rightUnitor_eq := ?_ }
  · intro X Y Z f
    change F.map (P.map (show (X,Y) ⟶ (X,Z) from (𝟙 X, f))) = _
    rw [tensorAt_map F P c, Functor.map_id, id_tensorHom]
  · intro X Z f Y
    change F.map (P.map (show (X,Y) ⟶ (Z,Y) from (f, 𝟙 Y))) = _
    rw [tensorAt_map F P c, Functor.map_id, tensorHom_id]
  · intro X U Y V f g
    exact tensorAt_map F P c f g
  · intro X Y Z
    exact hF.map_preimage _
  · intro X
    exact hF.map_preimage _
  · intro X
    exact hF.map_preimage _

def monoidal : MonoidalCategory D :=
  letI : F.Faithful := hF.faithful
  letI : MonoidalCategoryStruct D := operations F hF P c unit e
  Monoidal.induced F (data F hF P c unit e)

def strongMonoidal :
    letI := monoidal F hF P c unit e
    F.Monoidal := by
  letI : F.Faithful := hF.faithful
  letI : MonoidalCategoryStruct D := operations F hF P c unit e
  exact Monoidal.fromInducedMonoidal F (data F hF P c unit e)

end
end GLCInducePointwise

open CategoryTheory MonoidalCategory
namespace GLCBraidedInverse
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type w} [Category.{z} D] [MonoidalCategory D] [BraidedCategory D]
  (e : C ≌ D) [e.functor.Braided] [e.inverse.Monoidal] [e.IsMonoidal]

def inverseBraided : e.inverse.Braided where
  braided X Y := by
    apply e.functor.map_injective
    apply (cancel_mono (e.counit.app (Y ⊗ X))).mp
    simp only [Functor.map_comp, Category.assoc]
    have h := e.counit.naturality (β_ X Y).hom
    change e.functor.map (e.inverse.map (β_ X Y).hom) ≫ e.counit.app (Y ⊗ X) =
      e.counit.app (X ⊗ Y) ≫ (β_ X Y).hom at h
    rw [h, ← Category.assoc, e.functor_map_μ_inverse_comp_counit_app_tensor,
      e.functor_map_μ_inverse_comp_counit_app_tensor, Functor.map_braiding]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
    exact congrArg (fun f => Functor.OplaxMonoidal.δ e.functor (e.inverse.obj X) (e.inverse.obj Y) ≫ f)
      (BraidedCategory.braiding_naturality (e.counit.app X) (e.counit.app Y))

end
end GLCBraidedInverse
