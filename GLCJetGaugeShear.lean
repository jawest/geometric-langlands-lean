import GLCJetGaugeTransport
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.FinCases

open Matrix Matrix.GeneralLinearGroup
namespace GLCJet.GaugeTransport.Shear
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {R S : Type} [CommRing R] [CommRing S]

def upperM (r : R) : Matrix (Fin 2) (Fin 2) R := !![1,r;0,1]
def lowerM (r : R) : Matrix (Fin 2) (Fin 2) R := !![1,0;r,1]
def upper (r : R) : GL (Fin 2) R where
  val := upperM r
  inv := upperM (-r)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upperM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [upperM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
def lower (r : R) : GL (Fin 2) R where
  val := lowerM r
  inv := lowerM (-r)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lowerM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lowerM, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

@[simp] theorem upper_zero : upper (0:R) = 1 := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [upper, upperM, Matrix.one_apply]
@[simp] theorem lower_zero : lower (0:R) = 1 := by
  apply Units.ext
  ext i j; fin_cases i <;> fin_cases j <;> simp [lower, lowerM, Matrix.one_apply]

theorem map_upper (f : R →+* S) (r : R) : map f (upper r) = upper (f r) := by
  apply Units.ext
  ext i j
  change (map f (upper r)) i j = (upper (f r)) i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [upper,upperM]
theorem map_lower (f : R →+* S) (r : R) : map f (lower r) = lower (f r) := by
  apply Units.ext
  ext i j
  change (map f (lower r)) i j = (lower (f r)) i j
  rw [Matrix.GeneralLinearGroup.map_apply]
  fin_cases i <;> fin_cases j <;> simp [lower,lowerM]

theorem forward00 (r s : R) : (upper r * lower s) 0 0 = 1+r*s := by
  change (upperM r * lowerM s) 0 0 = _
  simp [upperM,lowerM,Matrix.mul_apply,Fin.sum_univ_two]

theorem reversed00 (r s : R) : (lower s * upper r) 0 0 = 1 := by
  change (lowerM s * upperM r) 0 0 = _
  simp [upperM,lowerM,Matrix.mul_apply,Fin.sum_univ_two]

end
end GLCJet.GaugeTransport.Shear
