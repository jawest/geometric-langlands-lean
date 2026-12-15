import GLCAffineCechLinearTriangle
import GLCAffineCechAlignmentTools

/-! Functorial lift of the affine module triangle to associated sheaves. -/

open GLCAffineCechAlignmentTools
open CategoryTheory ModuleCat TensorProduct GLCAffineTripleScalar GLCAffineTildeFunctor
namespace GLCAffineCechLift
noncomputable section
universe u v w z
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 220
set_option maxHeartbeats 160000

/-- Apply the two changes of model and keep the conjugation inside the functor. -/
theorem change_functor_models {C : Type u} [Category.{v} C] {E : Type w} [Category.{z} E]
    (F : C ⥤ E) {X Y : E} {M N M' N' : C}
    (x : X ≅ F.obj M) (y : Y ≅ F.obj N) (s : M ≅ M') (t : N ≅ N')
    (f : X ⟶ Y) (g : M ⟶ N) (h : f ≫ y.hom = x.hom ≫ F.map g) :
    f ≫ (y ≪≫ F.mapIso t).hom = (x ≪≫ F.mapIso s).hom ≫ F.map (s.inv ≫ g ≫ t.hom) := by
  simpa only [Functor.map_comp, Functor.mapIso_inv, Functor.mapIso_hom] using
    change_models x y (F.mapIso s) (F.mapIso t) f (F.map g) h

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "T" => ((B ⊗[A] B) ⊗[A] B)
variable (P : ModuleCat.{u} B)

/-- Direct scalar-extension module, retaining the nominal action of its slot. -/
def directModule (i : Slot) : ModuleCat.{u} T :=
  @ModuleCat.of T _ (SlotRing A B i ⊗[B] P) _
    (inferInstanceAs (Module (SlotRing A B i) (SlotRing A B i ⊗[B] P)))

variable [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)

/-- Bundled normalized face 12. -/
def face12 : directModule A B P .first ⟶ directModule A B P .second :=
  ConcreteCategory.ofHom (GLCAffineCechLinear12.linearFace A B P D)

/-- Bundled normalized face 13. -/
def face13 : directModule A B P .first ⟶ directModule A B P .third :=
  ConcreteCategory.ofHom (GLCAffineCechLinear13.linearFace A B P D)

/-- Bundled normalized face 23. -/
def face23 : directModule A B P .second ⟶ directModule A B P .third :=
  ConcreteCategory.ofHom (GLCAffineCechLinear23.linearFace A B P D)

theorem bundled_triangle : face12 A B P D ≫ face23 A B P D = face13 A B P D :=
  ModuleCat.hom_ext (GLCAffineCechLinearTriangle.triangle A B P D)

/-- The triangle on the direct associated module sheaves. -/
theorem normalized_triangle :
    (tildeFunctor T).map (face12 A B P D) ≫ (tildeFunctor T).map (face23 A B P D) =
      (tildeFunctor T).map (face13 A B P D) :=
  ((tildeFunctor T).map_comp _ _).symm.trans
    (congrArg (fun f => (tildeFunctor T).map f) (bundled_triangle A B P D))

end
end GLCAffineCechLift
