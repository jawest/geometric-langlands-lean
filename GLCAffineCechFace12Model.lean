import GLCAffineTransportedTransition
import GLCAffineTripleScalar

/-! The scalar model of the actual Čech transition on face 12. -/

open CategoryTheory AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackTower GLCAffineTripleSheaf
open GLCAffineTildeFunctor GLCAffinePullbackNatural GLCAffineTransportedTransition
open GLCAffineOverlapModule GLCAffineOverlapScheme GLCAffineCechSheaf GLCAffineTripleOverlap

namespace GLCAffineCechFace12Model
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000

section Iterated
variable {X Y Z : Scheme.{u}} {q : X ⟶ Y} {f g : Y ⟶ Z} {f' g' : X ⟶ Z}
variable {C : Type w} [Category.{v} C]
variable {F : C ⥤ Y.Modules} {G : C ⥤ X.Modules}
variable {K : Z.Modules} {U V : C}

/-- Comparing the endpoint by first using the intermediate model and then
applying the natural comparison for the further pullback. -/
def iteratedEndpoint (n : F ⋙ pull q ≅ G)
    (ef : q ≫ f = f') (α : (pull f).obj K ≅ F.obj U) :
    (pull f').obj K ≅ G.obj U :=
  ((pullAlong ef).app K).symm ≪≫ (pull q).mapIso α ≪≫ n.app U

theorem iteratedEndpoint_route (n : F ⋙ pull q ≅ G)
    (ef : q ≫ f = f') (α : (pull f).obj K ≅ F.obj U) :
    ((pullAlong ef).app K).hom ≫ (iteratedEndpoint n ef α).hom =
      (pull q).map α.hom ≫ (n.app U).hom := by
  simp only [iteratedEndpoint, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The scalar model of the transported transition in the iterated endpoint coordinates. -/
theorem iterated_transition (n : F ⋙ pull q ≅ G)
    (ef : q ≫ f = f') (eg : q ≫ g = g')
    (α : (pull f).obj K ≅ F.obj U) (β : (pull g).obj K ≅ F.obj V)
    (h : U ≅ V) :
    (transportPair ef eg (α ≪≫ F.mapIso h ≪≫ β.symm)).hom ≫
        (iteratedEndpoint n eg β).hom =
      (iteratedEndpoint n ef α).hom ≫ G.map h.hom := by
  simpa only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp] using
    transported_transition n ef eg α β h
      (iteratedEndpoint n ef α) (iteratedEndpoint n eg β)
      (Iso.refl _) (Iso.refl _)
      (by simpa only [Iso.refl_hom, Category.comp_id] using iteratedEndpoint_route n ef α)
      (by simpa only [Iso.refl_hom, Category.comp_id] using iteratedEndpoint_route n eg β)

end Iterated

section Face12
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
local notation "C₀" => B ⊗[A] B
local notation "RR" => RightRing A B
local notation "TR" => C₀ ⊗[A] B

local instance face12Algebra : Algebra RR TR :=
  (show RR →+* TR from (ring₁₂ A B).toRingHom).toAlgebra

/-- Scalar extension along the actual 12 face, with a fixed overlap ring model. -/
def face12Extension : ModuleCat.{u} RR ⥤ ModuleCat.{u} TR := tensorFunctor RR TR

local notation "E" => face12Extension A B
local notation "N" => pullToTensorNatIso (R := RR) (S := TR)

variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
local notation "LM" => ModuleCat.of RR (GLCAffineCechTransition.LeftExtension A B P)
local notation "RM" => ModuleCat.of RR (RR ⊗[B] P)

local notation "p₁" => (pair₁₂ A B ≫ first A B)
local notation "p₂" => (pair₁₂ A B ≫ second A B)

theorem pair12_eq_spec :
    pair₁₂ A B = Spec.map (CommRingCat.ofHom (algebraMap RR TR)) := rfl

/-- Left endpoint written as the scalar extension of its double-overlap model. -/
def leftModel : (pull p₁).obj (tilde P) ≅ tilde ((E).obj LM) :=
  iteratedEndpoint N (q := pair₁₂ A B) rfl (firstPullIso A B P)

/-- Right endpoint written as the scalar extension of its double-overlap model. -/
def rightModel : (pull p₂).obj (tilde P) ≅ tilde ((E).obj RM) :=
  iteratedEndpoint N (q := pair₁₂ A B) rfl (secondPullIso A B P)

variable (D : GLCAmitsurCoaction.Datum A B P)

/-- In the iterated endpoint coordinates the actual face-12 transition is
extension of scalars of the linear double-overlap Čech transition. -/
theorem transition12_model :
    (transition₁₂ A B P D).hom ≫ (rightModel A B P).hom =
      (leftModel A B P).hom ≫
        (tildeFunctor TR).map ((E).map
          (GLCAffineCechTransition.cechTransition A B P D).toModuleIso.hom) := by
  unfold transition₁₂ cechSheafIso leftModel rightModel sheafIso
  exact iterated_transition N (q := pair₁₂ A B) rfl rfl
    (firstPullIso A B P) (secondPullIso A B P)
    (GLCAffineCechTransition.cechTransition A B P D).toModuleIso


/-- Cancelling the source model isomorphism exposes the extended module map itself. -/
theorem transition12_conjugate :
    (leftModel A B P).inv ≫ (transition₁₂ A B P D).hom ≫ (rightModel A B P).hom =
      (tildeFunctor TR).map ((E).map
        (GLCAffineCechTransition.cechTransition A B P D).toModuleIso.hom) := by
  rw [transition12_model, Iso.inv_hom_id_assoc]

end Face12
end
end GLCAffineCechFace12Model
