import GLCEtaleDerivationsCommute
import GLCJetCommutingExtension

namespace GLCJet.EtaleTensor
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

abbrev Plane := MvPolynomial (Fin 2) ℚ

variable {B : Type} [CommRing B] [Algebra ℚ B] [Algebra Plane B]
  [IsScalarTower ℚ Plane B] [Algebra.FormallyEtale Plane B]

def chartPartial (i : Fin 2) : Derivation ℚ B B :=
  extendBaseDerivation (MvPolynomial.pderiv i)

theorem chartPartial_base (i : Fin 2) (a : Plane) :
    chartPartial (B := B) i (algebraMap Plane B a) =
      algebraMap Plane B (MvPolynomial.pderiv i a) :=
  extendBaseDerivation_apply _ _

theorem chartPartials_commute (i j : Fin 2) :
    Function.Commute (chartPartial (B := B) i) (chartPartial (B := B) j) :=
  extendBaseDerivations_commute _ _ (FramedCurvature.partials_commute i j)

end
end GLCJet.EtaleTensor
