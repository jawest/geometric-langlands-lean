import GLCCosimplicialAcyclicReplacement
import GLCSimplexFunctorialReplacement

open CategoryTheory CategoryTheory.Limits
open GLCSimplexFunctorialEffacement GLCCosimplicialAcyclicReplacement
open GLCCosimplicialTotalLocalization GLCCosimplicialAcyclicComplexTotal
open GLCCosimplicialResolutionLimitComparison GLCCosimplicialPointwiseTotal
open GLCFirstQuadrantBottom
noncomputable section
universe u
namespace GLCCosimplicialFunctorialDerivedLimit
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option warningAsError true
variable (A : Type u) [CommRing A]
local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

def cofreeDegreewiseLimit : Inputs A ⥤ Outputs A :=
  totalReplacement A ⋙ (cosimplicialLim (R := A)).mapHomologicalComplex up

def cofreeSignedTotal : Inputs A ⥤ Outputs A :=
  totalReplacement A ⋙ totalFunctor A

/-- Natural localized isomorphism induced by the actual cofree augmentation. -/
def cofreeAugmentIso :
    totalFunctor A ⋙ (targetQis A).Q ≅ cofreeSignedTotal A ⋙ (targetQis A).Q :=
  NatIso.ofComponents
    (fun X => Localization.isoOfHom (targetQis A).Q (targetQis A)
      (totalMap (totalAugment A X)) (totalAugment_coface_quasiIso A X))
    (by
      intro X Y f
      simp only [Localization.isoOfHom_hom, Functor.comp_map]
      change (targetQis A).Q.map ((totalFunctor A).map f) ≫
        (targetQis A).Q.map ((totalFunctor A).map (totalAugment A Y)) =
        (targetQis A).Q.map ((totalFunctor A).map (totalAugment A X)) ≫
          (targetQis A).Q.map ((totalFunctor A).map ((totalReplacement A).map f))
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
      have hn := (totalAugmentNat A).naturality f
      change f ≫ totalAugment A Y = totalAugment A X ≫ (totalReplacement A).map f at hn
      rw [hn])

/-- The degreewise limit of the replacement maps quasi-isomorphically into its
signed total, naturally in the original strict nonnegative complex. -/
def cofreeBottomIso :
    cofreeDegreewiseLimit A ⋙ (targetQis A).Q ≅ cofreeSignedTotal A ⋙ (targetQis A).Q :=
  NatIso.ofComponents
    (fun X => Localization.isoOfHom (targetQis A).Q (targetQis A)
      (bottomMap (bottom ((totalReplacement A).obj X)))
      (limit_to_total_of_acyclic _ (totalReplacement_rightDerived_isZero A X)))
    (by
      intro X Y f
      simp only [Localization.isoOfHom_hom, Functor.comp_map]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg ((targetQis A).Q.map) (limit_to_total_natural
        ((totalReplacement A).obj X) ((totalReplacement A).map f)).symm)

def cofreeLimitNatIso :
    totalFunctor A ⋙ (targetQis A).Q ≅ cofreeDegreewiseLimit A ⋙ (targetQis A).Q :=
  cofreeAugmentIso A ≪≫ (cofreeBottomIso A).symm

def localizedCofreeLimitNatIso :
    (pointwiseQis A).Q ⋙ localizedTotal A ≅ cofreeDegreewiseLimit A ⋙ (targetQis A).Q :=
  localizedTotalFac A ≪≫ cofreeLimitNatIso A

end GLCCosimplicialFunctorialDerivedLimit
