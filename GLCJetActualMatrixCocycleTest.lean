import GLCJetActualMatrixCocycle
import GLCJetMatrixCocycleTest

open MvPolynomial GLCJet.TripleCoordinates Matrix
open GLCJet.CoefficientJet.MatrixCocycleTest
namespace GLCJet.CoefficientJet.ActualMatrixCocycleTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

theorem actual_shear_cocycle (n : ℕ) :
    actualMatrixCocycle ℚ (Fin 2) n (shear.map (representInPair ℚ (Fin 2) n)) :=
  (coordinate_cocycle_iff_actual ℚ (Fin 2) n shear).mp (shear_is_cocycle n)

theorem actual_noncommuting_fails :
    ¬ actualMatrixCocycle ℚ (Fin 2) 2 (twoDirections.map (representInPair ℚ (Fin 2) 2)) := by
  intro h
  have e := coordinate_cocycle_of_actual ℚ (Fin 2) 2 twoDirections h 0 0
  have hz := noncommuting_order_read.1
  unfold mixedRead at hz
  rw [map_sub, e, sub_self, map_zero] at hz
  exact neg_ne_zero.mpr one_ne_zero hz.symm

end
end GLCJet.CoefficientJet.ActualMatrixCocycleTest
