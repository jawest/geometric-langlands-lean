import GLCSignedSquareMatrix

open TrivSqZeroExt
namespace GLCJet.TaylorSquare
noncomputable section
universe v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 155000
set_option synthInstance.maxSize 512

variable (A : Type v) [CommRing A]
variable {m : Type w} [Fintype m] [DecidableEq m]

def crossInclude : A →+ Box A where
  toFun a := ⟨0,⟨0,a⟩⟩
  map_zero' := rfl
  map_add' a b := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp

def crossMatrix : Matrix m m A →+ Matrix m m (Box A) := (crossInclude A).mapMatrix

omit [Fintype m] [DecidableEq m] in
theorem crossMatrix_left_inv (U : Matrix m m A) :
    readMatrix A (crossMatrix A U) = U := rfl

omit [Fintype m] [DecidableEq m] in
theorem s_decompose (U dU : Matrix m m A) :
    sMatrix A U dU = sMatrix A U 0 + crossMatrix A dU := by
  apply Matrix.ext
  intro i j
  change sTimes A (U i j) (dU i j) = sTimes A (U i j) 0 + crossInclude A (dU i j)
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [sTimes, crossInclude]

omit [Fintype m] [DecidableEq m] in
theorem t_decompose (U dU : Matrix m m A) :
    tMatrix A U dU = tMatrix A U 0 + crossMatrix A dU := by
  apply Matrix.ext
  intro i j
  change tTimes A (U i j) (dU i j) = tTimes A (U i j) 0 + crossInclude A (dU i j)
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [tTimes, crossInclude]

theorem box_st (a da b db : A) :
    sTimes A a da * tTimes A b db = crossInclude A (a*b) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [sTimes, tTimes, crossInclude, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

theorem box_ts (a da b db : A) :
    tTimes A a da * sTimes A b db = crossInclude A (a*b) := by
  rw [mul_comm (tTimes A a da) (sTimes A b db), box_st, mul_comm b a]

omit [DecidableEq m] in
theorem matrix_st (U dU V dV : Matrix m m A) :
    sMatrix A U dU * tMatrix A V dV = crossMatrix A (U*V) := by
  apply Matrix.ext
  intro i j
  change (sMatrix A U dU * tMatrix A V dV) i j = crossInclude A ((U*V) i j)
  simp [Matrix.mul_apply, map_sum, sMatrix, tMatrix, box_st]

omit [DecidableEq m] in
theorem matrix_ts (U dU V dV : Matrix m m A) :
    tMatrix A U dU * sMatrix A V dV = crossMatrix A (U*V) := by
  apply Matrix.ext
  intro i j
  change (tMatrix A U dU * sMatrix A V dV) i j = crossInclude A ((U*V) i j)
  simp [Matrix.mul_apply, map_sum, sMatrix, tMatrix, box_ts]

theorem whole_defect (U V dXV dYU : Matrix m m A) :
    (1 + sMatrix A U 0) * (1 + tMatrix A V dXV) -
        (1 + tMatrix A V 0) * (1 + sMatrix A U dYU) =
      crossMatrix A (dXV - dYU + (U*V - V*U)) := by
  simp only [mul_add, add_mul, one_mul, mul_one, matrix_st, matrix_ts, map_add, map_sub]
  rw [t_decompose A V dXV, s_decompose A U dYU]
  abel

theorem rectangle_matches_iff (U V dXV dYU : Matrix m m A) :
    (1 + sMatrix A U 0) * (1 + tMatrix A V dXV) =
        (1 + tMatrix A V 0) * (1 + sMatrix A U dYU) ↔
      dXV - dYU + (U*V - V*U) = 0 := by
  constructor
  · intro h
    rw [← cross_defect, h, sub_self, map_zero]
  · intro h
    apply sub_eq_zero.mp
    rw [whole_defect, h, map_zero]

end
end GLCJet.TaylorSquare
