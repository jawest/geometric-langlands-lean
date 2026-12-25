import GLCJetTaylorGenerator
import Mathlib.Algebra.Algebra.Rat

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000

def sourceCoord (n : ℕ) : B →+* CoordJet n :=
  (Ideal.Quotient.mk _).comp MvPolynomial.C

def targetCoord (n : ℕ) : B →+* CoordJet n :=
  (Ideal.Quotient.mk _).comp (PolyCoordinates.lawRight ℚ (Fin 2)).toRingHom

def increment (n : ℕ) (i : Fin 2) : CoordJet n :=
  Ideal.Quotient.mk _ (MvPolynomial.X i)

theorem increment_nilpotent (n : ℕ) (i : Fin 2) : increment n i ^ (n+1) = 0 := by
  rw [increment, ← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _

theorem target_X (n : ℕ) (i : Fin 2) :
    targetCoord n (MvPolynomial.X i) = sourceCoord n (MvPolynomial.X i) + increment n i := by
  change Ideal.Quotient.mk _ (PolyCoordinates.lawRight ℚ (Fin 2) (MvPolynomial.X i)) = _
  rw [PolyCoordinates.lawRight, MvPolynomial.aeval_X, map_add]
  rfl

theorem scalar_taylor_is_target (n : ℕ) (hn : 0 < n) :
    finiteTaylor (n+1) (by omega) (increment n 0) (increment n 1)
      (increment_nilpotent n 0) (increment_nilpotent n 1) (sourceCoord n)
      (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) = targetCoord n := by
  apply MvPolynomial.ringHom_ext
  · intro q
    rw [show (MvPolynomial.C q : B) = algebraMap ℚ B q from rfl,
      RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]
  · intro i
    fin_cases i
    · exact (finiteTaylor_X0 (n+1) (by omega) _ _ _ _ _).trans (target_X n 0).symm
    · exact (finiteTaylor_X1 (n+1) (by omega) _ _ _ _ _).trans (target_X n 1).symm

end
end GLCJet.OrdinaryTransport
