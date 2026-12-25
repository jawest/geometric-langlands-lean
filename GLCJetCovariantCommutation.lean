import GLCFramedIntrinsicCurvatureMatrix
import Mathlib.Logic.Function.Iterate

open TensorProduct
namespace GLCJet.FramedCurvature.Framed
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
variable {m : Type} [Fintype m] [DecidableEq m]

/-- The commutator of the two ordinary coordinate covariant derivatives
acts on every vector by the already checked intrinsic curvature matrix. -/
theorem directions_commutator (U V : Mat m) (z : Vec m) :
    direction 0 U (direction 1 V z) - direction 1 V (direction 0 U z) =
      (mixedCurvature ℚ (Fin 2) 0 1 U V).mulVecLin z := by
  have h := congrArg (fun f : Vec m →ₗ[P] Wedge2 ⊗[P] Vec m => f z) (curvature_matrix U V)
  change GLCCurveFlat.curvature (connection U V) (rule U V) z = matrixCurvature U V z at h
  rw [curvature_directions] at h
  change volume ⊗ₜ[P] (direction 0 U (direction 1 V z) - direction 1 V (direction 0 U z)) =
    volume ⊗ₜ[P] ((mixedCurvature ℚ (Fin 2) 0 1 U V).mulVecLin z) at h
  have hh := congrArg (matrixRead (m := m)) h
  simpa only [matrixRead_volume] using hh

theorem flat_iff_directions_commute (U V : Mat m) :
    GLCCurveFlat.Flat (connection U V) (rule U V) ↔
      Function.Commute (direction 0 U) (direction 1 V) := by
  constructor
  · intro flat z
    apply sub_eq_zero.mp
    rw [directions_commutator, (flat_iff_curvature_matrix U V).mp flat,
      Matrix.mulVecLin_zero, LinearMap.zero_apply]
  · intro commute z
    change GLCCurveFlat.curvature (connection U V) (rule U V) z = 0
    rw [curvature_directions, sub_eq_zero.mpr (commute z),tmul_zero]

theorem flat_iterates_commute (U V : Mat m)
    (h : GLCCurveFlat.Flat (connection U V) (rule U V)) (a b : ℕ) :
    Function.Commute ((direction 0 U : Vec m → Vec m)^[a])
      ((direction 1 V : Vec m → Vec m)^[b]) :=
  Function.Commute.iterate_iterate ((flat_iff_directions_commute U V).mp h) a b

end
end GLCJet.FramedCurvature.Framed
