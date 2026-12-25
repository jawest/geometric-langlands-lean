import GLCEtaleMatrixUniqueness
import GLCJetActualMatrixCocycleTest

open MvPolynomial Matrix
namespace GLCJet.EtalePolynomialFaces.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 3400000
set_option maxRecDepth 2400

open CoefficientJet (representInPair)
open CoefficientJet.MatrixCocycleTest (shear)
open PolyCoordinates (jetRestrict truncatedCoordinateEquiv)
open CoefficientJet.ActualMatrixCocycleTest (actual_shear_cocycle)

abbrev R := MvPolynomial (Fin 2) ℚ

def shearJet (n : ℕ) : Matrix (Fin 2) (Fin 2) (actualPair ℚ R n) :=
  shear.map (representInPair ℚ (Fin 2) n)

theorem shearJet_at_zero (n : ℕ) :
    (actualPairRestrict ℚ R (Nat.zero_le n)).mapMatrix (shearJet n) = 1 := by
  ext a b
  change jetRestrict ℚ (Fin 2) (Nat.zero_le n) (representInPair ℚ (Fin 2) n (shear a b)) = _
  rw [CoefficientJet.representInPair_restrict]
  apply (truncatedCoordinateEquiv ℚ (Fin 2) 0).injective
  rw [CoefficientJet.representInPair_coordinate]
  have hx : Ideal.Quotient.mk (PolyCoordinates.variablesIdeal ℚ (Fin 2)^(0+1))
      (X (0 : Fin 2)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa only [Nat.zero_add,pow_one] using Ideal.subset_span (Set.mem_range_self (0 : Fin 2))
  fin_cases a <;> fin_cases b <;> simp [shear, Matrix.one_apply, hx]

theorem actual_shear_first_jet_characterizes (n : ℕ) (hn : 1 ≤ n)
    (N : Matrix (Fin 2) (Fin 2) (actualPair ℚ R n))
    (HN : actualCocycle ℚ R n N)
    (N0 : (actualPairRestrict ℚ R (Nat.zero_le n)).mapMatrix N = 1)
    (H1 : (actualPairRestrict ℚ R hn).mapMatrix N =
      (actualPairRestrict ℚ R hn).mapMatrix (shearJet n)) :
    N = shearJet n := by
  letI : Algebra.FormallyEtale R R := by
    constructor
    intro B _ _ I _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun f => ⟨Algebra.ofId _ B, Subsingleton.elim _ f⟩⟩
  exact actual_etale_cocycle_first_jet_unique ℚ (Fin 2) R n hn N (shearJet n) HN
    (actual_shear_cocycle n) N0 (shearJet_at_zero n) H1

end
end GLCJet.EtalePolynomialFaces.Test
