import GLCSchemeModulePullback
import Mathlib.CategoryTheory.Adjunction.Unique

/-! Composition for actual pushforward and pullback of scheme module sheaves. -/

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open GLCSchemeModulePullback
namespace GLCSchemeModuleComposition
noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (g : X ⟶ Y) (f : Y ⟶ Z)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

/-- The actual pushforward for a composite agrees with iterated pushforward. -/
def pushCompIso : push (g ≫ f) ≅ push g ⋙ push f := Iso.refl _

/-- The comparison acts as the identity on sections on the iterated inverse image. -/
theorem pushCompIso_app (M : X.Modules) (U : Z.Opens)
    (x : ((push (g ≫ f)).obj M).val.obj (op U)) :
    ((pushCompIso g f).hom.app M).val.app (op U) x = x := rfl

/-- The actual pull-push adjunction for a morphism of schemes. -/
abbrev schemeAdj {A B : Scheme.{u}} (h : A ⟶ B) : pull h ⊣ push h :=
  SheafOfModules.pullbackPushforwardAdjunction (ringMap h)

/-- The adjoint comparison for iterated pullback and pullback along the composite. -/
def pullCompIso : pull f ⋙ pull g ≅ pull (g ≫ f) :=
  ((schemeAdj f).comp (schemeAdj g)).leftAdjointUniq
    ((schemeAdj (g ≫ f)).ofNatIsoRight (pushCompIso g f))

/-- Transposition of precomposition with the pullback comparison uses the direct
adjunction, followed by the canonical comparison on pushforwards. -/
theorem pullCompIso_homEquiv {N : Z.Modules} {M : X.Modules}
    (h : (pull (g ≫ f)).obj N ⟶ M) :
    ((schemeAdj f).comp (schemeAdj g)).homEquiv N M
        ((pullCompIso g f).hom.app N ≫ h) =
      (schemeAdj (g ≫ f)).homEquiv N M h ≫ (pushCompIso g f).hom.app M := by
  let a := (schemeAdj f).comp (schemeAdj g)
  let b := (schemeAdj (g ≫ f)).ofNatIsoRight (pushCompIso g f)
  change a.homEquiv N M ((a.leftAdjointUniq b).hom.app N ≫ h) = b.homEquiv N M h
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app]
  exact (b.homEquiv_unit N M h).symm

end
end GLCSchemeModuleComposition
