import GLCTripleJetsLocalFaces
import GLCSecondJetsMixedTest

open Algebra TensorProduct GLCJet.SecondDiagonal GLCJet.SecondDiagonal.Test
namespace GLCJet.TripleChart.Test
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2048

local notation "B" => GLCSecondOrderControl.B
local notation "u" => (1 + MvPolynomial.X (0 : Fin 2) : P)
local instance polyTripleCommRing : CommRing (Three ℚ P) :=
  Algebra.TensorProduct.instCommRing
local instance polyJetsCommRing : CommRing (Jets ℚ P 2) :=
  Ideal.Quotient.commRing (totalIdeal ℚ P ^ (2+1))

theorem denominator_reads_one : evalQuotient (x0 ℚ P 2 u) = 1 := by
  change evalQuotient (tripleQuotient ℚ P (point0 ℚ P u)) = 1
  rw [evalQuotient_repr]
  change evalThree (u ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] (1 : P))) = 1
  simp [evalThree, threeMap_tmul, eval0]

theorem denominator_unit : IsUnit (evalQuotient (x0 ℚ P 2 u)) := by
  rw [denominator_reads_one]
  exact isUnit_one

def readLoc : Loc ℚ P 2 u →+* B :=
  IsLocalization.Away.lift (x0 ℚ P 2 u) denominator_unit

theorem readLoc_source (z : Jets ℚ P 2) :
    readLoc (source ℚ P 2 u z) = evalQuotient z :=
  IsLocalization.Away.lift_eq (x0 ℚ P 2 u) denominator_unit z

def readChart : BaseJets ℚ P 2 u →+* B :=
  readLoc.comp (localizationEquiv ℚ P 2 u).symm.toRingHom

def chartMixed : BaseJets ℚ P 2 u :=
  localizationEquiv ℚ P 2 u (source ℚ P 2 u (tripleQuotient ℚ P (dx*dy)))

theorem read_chartMixed :
    readChart chartMixed = GLCSecondOrderControl.s * GLCSecondOrderControl.t := by
  change readLoc ((localizationEquiv ℚ P 2 u).symm (localizationEquiv ℚ P 2 u
    (source ℚ P 2 u (tripleQuotient ℚ P (dx*dy))))) = _
  rw [RingEquiv.symm_apply_apply, readLoc_source, evalQuotient_repr, map_mul]
  change evalThree dx * evalThree dy = _
  rw [eval_dx, eval_dy]

theorem chartMixed_nonzero : chartMixed ≠ 0 := by
  intro e
  have h := congrArg readChart e
  rw [read_chartMixed, map_zero] at h
  exact GLCSecondOrderControl.mixed_nonzero h

end
end GLCJet.TripleChart.Test
