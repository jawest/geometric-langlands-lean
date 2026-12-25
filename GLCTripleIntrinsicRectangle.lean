import GLCTripleRectangleMatrix
import GLCFramedCurvatureTest

open GLCJet.FramedCurvature GLCJet.FramedCurvature.Framed
namespace GLCJet.TripleCoordinates.Rectangle
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 512
variable (k : Type u) [CommRing k] (σ : Type v) [DecidableEq σ]
variable {m : Type w} [Fintype m] [DecidableEq m]

def longEdge : LocalChart.Jets k (A₀ k σ) 2 →+* TJ k σ 2 :=
  (TripleChart.edgeJet k (A₀ k σ) 2 0 2).toRingHom

theorem long_read_agree (i j : σ) :
    (forward k σ i j).comp (longEdge k σ) = (reverse k σ i j).comp (longEdge k σ) := by
  refine LocalChart.jet_hom_ext k (A₀ k σ) 2 (R := B k σ)
    (f := (forward k σ i j).comp (longEdge k σ))
    (g := (reverse k σ i j).comp (longEdge k σ)) ?_ ?_
  · intro a
    change forward k σ i j (TripleChart.edgeJet k (A₀ k σ) 2 0 2 (LocalChart.left k (A₀ k σ) 2 a)) =
      reverse k σ i j (TripleChart.edgeJet k (A₀ k σ) 2 0 2 (LocalChart.left k (A₀ k σ) 2 a))
    rw [TripleChart.edgeJet_left]
    change forward k σ i j (Ideal.Quotient.mk _ (p0 k σ a)) =
      reverse k σ i j (Ideal.Quotient.mk _ (p0 k σ a))
    rw [forward_source,reverse_source]
  · intro a
    change forward k σ i j (TripleChart.edgeJet k (A₀ k σ) 2 0 2 (LocalChart.right k (A₀ k σ) 2 a)) =
      reverse k σ i j (TripleChart.edgeJet k (A₀ k σ) 2 0 2 (LocalChart.right k (A₀ k σ) 2 a))
    rw [TripleChart.edgeJet_right]
    change forward k σ i j (Ideal.Quotient.mk _ (p2 k σ a)) =
      reverse k σ i j (Ideal.Quotient.mk _ (p2 k σ a))
    rw [forward_target,reverse_target]

theorem common_long_edge_flat_matrix (i j : σ) (U V : Matrix m m (A₀ k σ))
    (L : Matrix m m (LocalChart.Jets k (A₀ k σ) 2))
    (hf : pathForward k σ i j U V = (longEdge k σ).mapMatrix L)
    (hr : pathReverse k σ i j U V = (longEdge k σ).mapMatrix L) :
    mixedCurvature k σ i j U V = 0 := by
  apply (actual_rectangle_matches_iff k σ i j U V).mp
  rw [hf, hr]
  change ((forward k σ i j).mapMatrix.comp (longEdge k σ).mapMatrix) L =
    ((reverse k σ i j).mapMatrix.comp (longEdge k σ).mapMatrix) L
  rw [RingHom.mapMatrix_comp,RingHom.mapMatrix_comp,long_read_agree]

/-- Equality of the two specific sampled ordered rectangles is equivalent
to intrinsic flatness for the framed polynomial-plane connection. -/
theorem actual_rectangle_flat_iff {n : Type} [Fintype n] [DecidableEq n] (U V : Mat n) :
    (forward ℚ (Fin 2) 0 1).mapMatrix (pathForward ℚ (Fin 2) 0 1 U V) =
      (reverse ℚ (Fin 2) 0 1).mapMatrix (pathReverse ℚ (Fin 2) 0 1 U V) ↔
      GLCCurveFlat.Flat (connection U V) (rule U V) :=
  (actual_rectangle_matches_iff ℚ (Fin 2) 0 1 U V).trans (flat_iff_curvature_matrix U V).symm

theorem actual_flat_control :
    (forward ℚ (Fin 2) 0 1).mapMatrix
      (pathForward ℚ (Fin 2) 0 1 (FramedCurvature.Test.upper (MvPolynomial.X 0))
        (FramedCurvature.Test.upper (MvPolynomial.X 1))) =
    (reverse ℚ (Fin 2) 0 1).mapMatrix
      (pathReverse ℚ (Fin 2) 0 1 (FramedCurvature.Test.upper (MvPolynomial.X 0))
        (FramedCurvature.Test.upper (MvPolynomial.X 1))) :=
  (actual_rectangle_flat_iff _ _).mpr FramedCurvature.Test.polynomial_flat

theorem actual_derivative_control :
    (forward ℚ (Fin 2) 0 1).mapMatrix
      (pathForward ℚ (Fin 2) 0 1 0 (FramedCurvature.Test.upper (MvPolynomial.X 0))) ≠
    (reverse ℚ (Fin 2) 0 1).mapMatrix
      (pathReverse ℚ (Fin 2) 0 1 0 (FramedCurvature.Test.upper (MvPolynomial.X 0))) :=
  fun h => FramedCurvature.Test.derivative_not_flat ((actual_rectangle_flat_iff _ _).mp h)

theorem actual_commutator_control :
    (forward ℚ (Fin 2) 0 1).mapMatrix
      (pathForward ℚ (Fin 2) 0 1 (FramedCurvature.Test.upper 1) (FramedCurvature.Test.lower 1)) ≠
    (reverse ℚ (Fin 2) 0 1).mapMatrix
      (pathReverse ℚ (Fin 2) 0 1 (FramedCurvature.Test.upper 1) (FramedCurvature.Test.lower 1)) :=
  fun h => FramedCurvature.Test.commutator_not_flat ((actual_rectangle_flat_iff _ _).mp h)

end
end GLCJet.TripleCoordinates.Rectangle
