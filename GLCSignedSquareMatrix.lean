import GLCJetTaylorStep
import Mathlib.Data.Matrix.Basic

open TrivSqZeroExt
namespace GLCJet.TaylorSquare
noncomputable section
universe v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 512

variable (A : Type v) [CommRing A]
variable {m : Type w} [Fintype m] [DecidableEq m]

def sTimes (a da : A) : Box A := ⟨⟨0,a⟩,⟨0,da⟩⟩
def tTimes (a da : A) : Box A := ⟨0,⟨a,da⟩⟩

/-- Coefficient of the product of the two independent square-zero
parameters: take the second coordinate twice. -/
def crossRead : Box A →+ A :=
  (sndHom A A).toAddMonoidHom.comp (sndHom (Dual A) (Dual A)).toAddMonoidHom

theorem crossRead_def (x : Box A) : crossRead A x = x.snd.snd := rfl

theorem cross_sTimes (a da : A) : crossRead A (sTimes A a da) = da := rfl
theorem cross_tTimes (a da : A) : crossRead A (tTimes A a da) = da := rfl

theorem cross_st (a da b db : A) :
    crossRead A (sTimes A a da * tTimes A b db) = a*b := by
  simp [crossRead_def, sTimes, tTimes, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

theorem cross_ts (a da b db : A) :
    crossRead A (tTimes A a da * sTimes A b db) = a*b := by
  rw [mul_comm (tTimes A a da) (sTimes A b db), cross_st, mul_comm b a]

def readMatrix : Matrix m m (Box A) →+ Matrix m m A := (crossRead A).mapMatrix

def sMatrix (U dU : Matrix m m A) : Matrix m m (Box A) := fun i j => sTimes A (U i j) (dU i j)
def tMatrix (V dV : Matrix m m A) : Matrix m m (Box A) := fun i j => tTimes A (V i j) (dV i j)

omit [Fintype m] in
theorem read_one : readMatrix A (1 : Matrix m m (Box A)) = 0 := by
  apply Matrix.ext
  intro i j
  change crossRead A ((1 : Matrix m m (Box A)) i j) = 0
  by_cases h : i=j <;> simp [Matrix.one_apply, h, crossRead_def]

omit [Fintype m] [DecidableEq m] in
theorem read_sMatrix (U dU : Matrix m m A) : readMatrix A (sMatrix A U dU) = dU := rfl
omit [Fintype m] [DecidableEq m] in
theorem read_tMatrix (V dV : Matrix m m A) : readMatrix A (tMatrix A V dV) = dV := rfl

omit [DecidableEq m] in
theorem read_st (U dU V dV : Matrix m m A) :
    readMatrix A (sMatrix A U dU * tMatrix A V dV) = U * V := by
  apply Matrix.ext
  intro i j
  change crossRead A ((sMatrix A U dU * tMatrix A V dV) i j) = (U*V) i j
  simp [Matrix.mul_apply, map_sum, sMatrix, tMatrix, cross_st]

omit [DecidableEq m] in
theorem read_ts (U dU V dV : Matrix m m A) :
    readMatrix A (tMatrix A U dU * sMatrix A V dV) = U * V := by
  apply Matrix.ext
  intro i j
  change crossRead A ((tMatrix A U dU * sMatrix A V dV) i j) = (U*V) i j
  simp [Matrix.mul_apply, map_sum, sMatrix, tMatrix, cross_ts]

/-- The forward route sees the derivative of the Y coefficient in the
X direction and the ordered product UV. -/
theorem cross_forward (U V dXV : Matrix m m A) :
    readMatrix A ((1 + sMatrix A U 0) * (1 + tMatrix A V dXV)) = dXV + U*V := by
  simp only [mul_add, add_mul, one_mul, mul_one, map_add, read_one, read_sMatrix, read_tMatrix, read_st,
    zero_add, add_zero]

/-- The reversed route sees the derivative of the X coefficient in the
Y direction and the ordered product VU. -/
theorem cross_reverse (U V dYU : Matrix m m A) :
    readMatrix A ((1 + tMatrix A V 0) * (1 + sMatrix A U dYU)) = dYU + V*U := by
  simp only [mul_add, add_mul, one_mul, mul_one, map_add, read_one, read_sMatrix, read_tMatrix, read_ts,
    zero_add, add_zero]

/-- In scalar coefficients these are the ordered mixed terms. The
matrix coefficients need not commute. -/
theorem cross_defect (U V dXV dYU : Matrix m m A) :
    readMatrix A
      ((1 + sMatrix A U 0) * (1 + tMatrix A V dXV) -
        (1 + tMatrix A V 0) * (1 + sMatrix A U dYU)) =
    dXV - dYU + (U*V - V*U) := by
  rw [map_sub, cross_forward, cross_reverse]
  abel

end
end GLCJet.TaylorSquare
