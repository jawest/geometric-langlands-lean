import GLCProjectiveEffectiveRecover
import GLCTwoChartReverseDescent

/-! On the thickened projective line, compatible affine frames reconstruct
the given actual module sheaf, with its original frames. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition
namespace GLC1.ProjectiveLine.Effective
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
open Polynomial TwoChart InfLine Cartier.Direct

variable {k : Type u} [Field k]
abbrev dualChartLine (k : Type u) [Field k] :=
  tilde (ModuleCat.of (DualNumber k[X]) (DualNumber k[X]))

variable {S : (space k).Modules}
  (frames : ∀ i : Side.{u}, (pull (chart k i)).obj S ≅ dualChartLine k)

abbrev frameLeg (i : Side.{u}) : S ⟶ arm k i :=
  ReverseDescent.leg (chart k) frames i

def framedCommon (w : Weights k) (i : Side.{u}) :=
  Charts.onOverlap (chart k i) (opening k i) (common k) (route k i) (frames i) ≪≫ toCommon k w i

variable {w : Weights k}
  (h : framedCommon frames w Side.zero = framedCommon frames w Side.infinity)

abbrev compareFrames : S ⟶ glued k w :=
  ReverseDescent.comparison (chart k) (opening k) (common k) (route k) (toCommon k w) frames h

theorem compareFrames_proj (i : Side.{u}) :
    compareFrames frames h ≫ proj k w i = frameLeg frames i :=
  ReverseDescent.comparison_proj (chart k) (opening k) (common k) (route k) (toCommon k w)
    frames h i

abbrev compareFramesIso : S ≅ glued k w :=
  ReverseDescent.comparisonIso (chart k) (opening k) (common k) (route k) (square k)
    (covers k) (toCommon k w) frames h

theorem compareFrames_restrict (i : Side.{u}) :
    (pull (chart k i)).map (compareFramesIso frames h).hom ≫ (chartIso k w i).hom =
      (frames i).hom :=
  ReverseDescent.comparison_restrict (chart k) (opening k) (common k) (route k) (square k)
    (covers k) (toCommon k w) frames h i

end
end GLC1.ProjectiveLine.Effective
