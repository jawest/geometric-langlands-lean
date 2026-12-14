import GLCAffineTripleOverlap
import GLCAffineCechSheaf
import GLCAffinePullbackTower

/-! The three actual Čech sheaf transitions on a single triple overlap. -/

open CategoryTheory Opposite AlgebraicGeometry ModuleCat TensorProduct
open GLCSchemeModulePullback GLCAffinePullbackTower
open GLCAffineTripleOverlap GLCAffineOverlapScheme GLCAffineCechSheaf
namespace GLCAffineTripleSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000

section Transport
variable {X Y Z : Scheme.{u}} {q : X ⟶ Y} {f g : Y ⟶ Z} {f' g' : X ⟶ Z}
variable {K : Z.Modules}

/-- Pull a comparison back to another scheme and transport its endpoints
along specified equalities of composite scheme maps. -/
def transportPair (ef : q ≫ f = f') (eg : q ≫ g = g')
    (i : (pull f).obj K ≅ (pull g).obj K) :
    (pull f').obj K ≅ (pull g').obj K :=
  ((pullAlong ef).app K).symm ≪≫ (pull q).mapIso i ≪≫ (pullAlong eg).app K

/-- Removing the endpoint identifications gives the original pulled-back transition. -/
theorem transportPair_conjugate (ef : q ≫ f = f') (eg : q ≫ g = g')
    (i : (pull f).obj K ≅ (pull g).obj K) :
    ((pullAlong ef).app K).hom ≫ (transportPair ef eg i).hom ≫ ((pullAlong eg).app K).inv =
      (pull q).map i.hom := by
  simp only [transportPair, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end Transport

section Triple
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable (P : ModuleCat.{u} B) [Module A P] [IsScalarTower A B P]
variable (D : GLCAmitsurCoaction.Datum A B P)
local notation "p₁" => (pair₁₂ A B ≫ first A B)
local notation "p₂" => (pair₁₂ A B ≫ second A B)
local notation "p₃" => point₃ A B

/-- Transition on the first and second sheaves of the triple overlap. -/
def transition₁₂ :
    (pull p₁).obj (tilde P) ≅ (pull p₂).obj (tilde P) :=
  transportPair (q := pair₁₂ A B) (f := first A B) (g := second A B)
    rfl rfl (cechSheafIso A B P D)

/-- Transition on the first and third sheaves of the same overlap. -/
def transition₁₃ :
    (pull p₁).obj (tilde P) ≅ (pull p₃).obj (tilde P) :=
  transportPair (pair₁₃_first A B) (pair₁₃_second A B) (cechSheafIso A B P D)

/-- Transition on the second and third sheaves of the same overlap. -/
def transition₂₃ :
    (pull p₂).obj (tilde P) ≅ (pull p₃).obj (tilde P) :=
  transportPair (pair₂₃_first A B) (pair₂₃_second A B) (cechSheafIso A B P D)

/-- The two-step route whose comparison with the direct route is the cocycle law. -/
def viaMiddle :
    (pull p₁).obj (tilde P) ≅ (pull p₃).obj (tilde P) :=
  transition₁₂ A B P D ≪≫ transition₂₃ A B P D

theorem viaMiddle_hom :
    (viaMiddle A B P D).hom = (transition₁₂ A B P D).hom ≫ (transition₂₃ A B P D).hom :=
  rfl

theorem transition₁₃_conjugate :
    ((pullAlong (pair₁₃_first A B)).app (tilde P)).hom ≫ (transition₁₃ A B P D).hom ≫
        ((pullAlong (pair₁₃_second A B)).app (tilde P)).inv =
      (pull (pair₁₃ A B)).map (cechSheafIso A B P D).hom :=
  transportPair_conjugate (pair₁₃_first A B) (pair₁₃_second A B) (cechSheafIso A B P D)

theorem transition₂₃_conjugate :
    ((pullAlong (pair₂₃_first A B)).app (tilde P)).hom ≫ (transition₂₃ A B P D).hom ≫
        ((pullAlong (pair₂₃_second A B)).app (tilde P)).inv =
      (pull (pair₂₃ A B)).map (cechSheafIso A B P D).hom :=
  transportPair_conjugate (pair₂₃_first A B) (pair₂₃_second A B) (cechSheafIso A B P D)

end Triple
end
end GLCAffineTripleSheaf
