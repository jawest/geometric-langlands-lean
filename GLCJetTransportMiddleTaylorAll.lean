import GLCJetTransportTripleEdges
import GLCJetMiddleTaylor

open GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000

theorem rectangular_ringHom {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (N : ℕ) (x y : R) (a : ℕ → ℕ → R) :
    h (rectangular N x y a) = rectangular N (h x) (h y) (fun i j => h (a i j)) := by
  simp only [rectangular, finiteSeries, map_sum, map_mul, map_pow]

theorem triple_edge_01_target (n : ℕ) (a : B) :
    tripleEdgeCoord n 0 1 (targetCoord n a) = tripleMiddle n a := by
  change tripleEdgeCoord n 0 1
    (Ideal.Quotient.mk _ (PolyCoordinates.lawRight ℚ (Fin 2) a)) = _
  rw [tripleEdgeCoord_repr, MiddleTaylor.face_right]
  change Ideal.Quotient.mk _ (coordinates ℚ (Fin 2) (p1 ℚ (Fin 2) a)) = _
  rw [eval_point1]
  rfl

/-- The scalar coefficients of the second edge are evaluated at the
middle endpoint, which is the Taylor translation along the first edge. -/
theorem triple_middle_scalar_taylor (n : ℕ) (hn : 0 < n) (a : B) :
    rectangular (n+1) (tripleStep n (.inl 0)) (tripleStep n (.inl 1))
      (fun i j => tripleSource n (scalarCoefficient (i,j) a)) = tripleMiddle n a := by
  have he := DFunLike.congr_fun (scalar_taylor_is_target n hn) a
  change rectangular (n+1) (increment n 0) (increment n 1)
    (fun i j => sourceCoord n (scalarCoefficient (i,j) a)) = targetCoord n a at he
  have h := congrArg (tripleEdgeCoord n 0 1) he
  simp only [rectangular_ringHom, triple_edge_01_step, triple_edge_01_source,
    triple_edge_01_target] at h
  exact h

variable {m : Type} [Fintype m]

/-- On the actual second face, every coefficient is evaluated at
the middle endpoint while both increments are taken along that face. -/
theorem triple_transport_12_rect
    (U V : GLCJet.FramedCurvature.Framed.Mat m) (n : ℕ)
    (v : GLCJet.FramedCurvature.Framed.Vec m) (k : m) :
    jetEquiv ℚ (Fin 2) n (GLCJet.TripleChart.edgeJet ℚ B n 1 2 (transport U V n v k)) =
      rectangular (n+1) (tripleStep n (.inr 0)) (tripleStep n (.inr 1))
        (fun i j => tripleMiddle n (coefficient U V (i,j) v k)) := by
  let E := PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n
  have h : tripleEdgeCoord n 1 2 (E (transport U V n v k)) =
      jetEquiv ℚ (Fin 2) n (GLCJet.TripleChart.edgeJet ℚ B n 1 2 (transport U V n v k)) := by
    change jetEquiv ℚ (Fin 2) n
      (GLCJet.TripleChart.edgeJet ℚ B n 1 2 (E.symm (E (transport U V n v k)))) = _
    rw [RingEquiv.symm_apply_apply]
  rw [← h]
  change tripleEdgeCoord n 1 2
    (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n (transport U V n v k)) = _
  rw [transport_coordinate_rectangular, rectangular_ringHom, triple_edge_12_step, triple_edge_12_step]
  simp only [triple_edge_12_source]

end
end GLCJet.OrdinaryTransport
