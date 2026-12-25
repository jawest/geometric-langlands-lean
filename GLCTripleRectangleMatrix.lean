import GLCTripleRectangleEndpoints
import GLCSignedSquareDefect
import GLCFramedCurvatureFormula

open Algebra TensorProduct MvPolynomial TrivSqZeroExt
open GLCJet.TaylorSquare GLCJet.FramedCurvature
namespace GLCJet.TripleCoordinates.Rectangle
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400
variable (k : Type u) [CommRing k] (σ : Type v) [DecidableEq σ]
variable {m : Type w} [Fintype m] [DecidableEq m]

omit [DecidableEq σ] in
theorem stepX_origin (a : A₀ k σ) :
    Xstep (A₀ k σ) * origin k σ a = sTimes (A₀ k σ) a 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [Xstep, origin, sTimes, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

omit [DecidableEq σ] in
theorem stepY_origin (a : A₀ k σ) :
    Ystep (A₀ k σ) * origin k σ a = tTimes (A₀ k σ) a 0 := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [Ystep, origin, tTimes, fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

omit [DecidableEq σ] in
theorem stepY_shiftX (i : σ) (a : A₀ k σ) :
    Ystep (A₀ k σ) * alongX k σ i a =
      tTimes (A₀ k σ) a (MvPolynomial.pderiv i a) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [Ystep, alongX, first, derivEvaluation_fst, derivEvaluation_snd, tTimes,
      fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

omit [DecidableEq σ] in
theorem stepX_shiftY (j : σ) (a : A₀ k σ) :
    Xstep (A₀ k σ) * alongY k σ j a =
      sTimes (A₀ k σ) a (MvPolynomial.pderiv j a) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [Xstep, alongY, derivEvaluation_fst, derivEvaluation_snd, sTimes,
      fst_mul, snd_mul, op_smul_eq_smul, smul_eq_mul]

def source (a : A₀ k σ) : TJ k σ 2 := Ideal.Quotient.mk _ (p0 k σ a)
def middle (a : A₀ k σ) : TJ k σ 2 := Ideal.Quotient.mk _ (p1 k σ a)
def d01 (i : σ) : TJ k σ 2 := Ideal.Quotient.mk _ (step01 k σ i)
def d12 (i : σ) : TJ k σ 2 := Ideal.Quotient.mk _ (step12 k σ i)

def step (d : TJ k σ 2) (frame : A₀ k σ → TJ k σ 2)
    (M : Matrix m m (A₀ k σ)) : Matrix m m (TJ k σ 2) :=
  1 + M.map (fun a => d * frame a)

omit [DecidableEq σ] in
theorem eval_step (e : TJ k σ 2 →+* B k σ) (d : TJ k σ 2)
    (frame : A₀ k σ → TJ k σ 2) (M : Matrix m m (A₀ k σ)) :
    e.mapMatrix (step k σ d frame M) = 1 + M.map (fun a => e d * e (frame a)) := by
  rw [step,map_add,map_one]
  congr 1
  apply Matrix.ext
  intro a b
  change e (d * frame (M a b)) = e d * e (frame (M a b))
  exact map_mul e _ _

def pathForward (i j : σ) (U V : Matrix m m (A₀ k σ)) : Matrix m m (TJ k σ 2) :=
  step k σ (d01 k σ i) (source k σ) U * step k σ (d12 k σ j) (middle k σ) V
def pathReverse (i j : σ) (U V : Matrix m m (A₀ k σ)) : Matrix m m (TJ k σ 2) :=
  step k σ (d01 k σ j) (source k σ) V * step k σ (d12 k σ i) (middle k σ) U

theorem eval_forward (i j : σ) (U V : Matrix m m (A₀ k σ)) :
    (forward k σ i j).mapMatrix (pathForward k σ i j U V) =
      (1 + sMatrix (A₀ k σ) U 0) * (1 + tMatrix (A₀ k σ) V (dMatrix k σ i V)) := by
  rw [pathForward,map_mul,eval_step,eval_step]
  apply congrArg₂ (· * ·)
  · apply congrArg (1 + ·)
    apply Matrix.ext
    intro a b
    change forward k σ i j (d01 k σ i) * forward k σ i j (source k σ (U a b)) = _
    rw [d01,source,forward01,forward_source,stepX_origin]
    rfl
  · apply congrArg (1 + ·)
    apply Matrix.ext
    intro a b
    change forward k σ i j (d12 k σ j) * forward k σ i j (middle k σ (V a b)) = _
    rw [d12,middle,forward12,forward_middle,stepY_shiftX]
    rfl

theorem eval_reverse (i j : σ) (U V : Matrix m m (A₀ k σ)) :
    (reverse k σ i j).mapMatrix (pathReverse k σ i j U V) =
      (1 + tMatrix (A₀ k σ) V 0) * (1 + sMatrix (A₀ k σ) U (dMatrix k σ j U)) := by
  rw [pathReverse,map_mul,eval_step,eval_step]
  apply congrArg₂ (· * ·)
  · apply congrArg (1 + ·)
    apply Matrix.ext
    intro a b
    change reverse k σ i j (d01 k σ j) * reverse k σ i j (source k σ (V a b)) = _
    rw [d01,source,reverse01,reverse_source,stepY_origin]
    rfl
  · apply congrArg (1 + ·)
    apply Matrix.ext
    intro a b
    change reverse k σ i j (d12 k σ i) * reverse k σ i j (middle k σ (U a b)) = _
    rw [d12,middle,reverse12,reverse_middle,stepX_shiftY]
    rfl

theorem actual_rectangle_defect (i j : σ) (U V : Matrix m m (A₀ k σ)) :
    readMatrix (A₀ k σ)
      ((forward k σ i j).mapMatrix (pathForward k σ i j U V) -
        (reverse k σ i j).mapMatrix (pathReverse k σ i j U V)) =
      mixedCurvature k σ i j U V := by
  rw [eval_forward,eval_reverse]
  exact cross_defect (A₀ k σ) U V _ _

theorem actual_rectangle_matches_iff (i j : σ) (U V : Matrix m m (A₀ k σ)) :
    (forward k σ i j).mapMatrix (pathForward k σ i j U V) =
      (reverse k σ i j).mapMatrix (pathReverse k σ i j U V) ↔
      mixedCurvature k σ i j U V = 0 := by
  rw [eval_forward,eval_reverse]
  exact rectangle_matches_iff (A₀ k σ) U V _ _

end
end GLCJet.TripleCoordinates.Rectangle
