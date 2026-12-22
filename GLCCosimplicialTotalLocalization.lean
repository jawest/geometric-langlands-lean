import GLCCosimplicialPointwiseTotal
import Mathlib.Algebra.Homology.Localization

open CategoryTheory
open GLCCosimplicialPointwiseTotal
noncomputable section
universe u
namespace GLCCosimplicialTotalLocalization
variable (R : Type u) [CommRing R]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

abbrev Inputs := CochainComplex (SimplexCategory ⥤ ModuleCat.{u} R) ℕ
abbrev Outputs := CochainComplex (ModuleCat.{u} R) ℕ

/-- Pointwise quasi-isomorphisms in the actual ordinary category of strict
nonnegative cosimplicial complexes. -/
def pointwiseQis : MorphismProperty (Inputs R) :=
  fun _ _ f => ∀ p, QuasiIso ((evaluate (R := R) p).map f)

def totalFunctor : Inputs R ⥤ Outputs R :=
  cofaceBicomplex (R := R) ⋙ HomologicalComplex₂.totalFunctor
    (ModuleCat.{u} R) up up up

abbrev targetQis := HomologicalComplex.quasiIso (ModuleCat.{u} R) up

theorem total_inverts :
    (pointwiseQis R).IsInvertedBy (totalFunctor R ⋙ (targetQis R).Q) := by
  intro X Y f hf
  apply Localization.inverts (targetQis R).Q (targetQis R)
  exact totalMap_quasiIso f hf

/-- The signed total descends to the actual ordinary localizations.
This is not a statement about a localization of homotopy-coherent diagrams. -/
def localizedTotal : (pointwiseQis R).Localization ⥤ (targetQis R).Localization :=
  Localization.lift (totalFunctor R ⋙ (targetQis R).Q) (total_inverts R) (pointwiseQis R).Q

def localizedTotalFac :
    (pointwiseQis R).Q ⋙ localizedTotal R ≅ totalFunctor R ⋙ (targetQis R).Q :=
  Localization.fac _ (total_inverts R) (pointwiseQis R).Q

@[reassoc]
theorem localizedTotal_natural {X Y : Inputs R} (f : X ⟶ Y) :
    (localizedTotal R).map ((pointwiseQis R).Q.map f) ≫ (localizedTotalFac R).hom.app Y =
      (localizedTotalFac R).hom.app X ≫ (targetQis R).Q.map (totalMap f) :=
  (localizedTotalFac R).hom.naturality f

end GLCCosimplicialTotalLocalization
