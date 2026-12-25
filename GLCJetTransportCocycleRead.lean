import GLCJetTransportMiddleTaylorAll
import GLCJetTransportMatrix
import GLCJetTransportComposeCoefficients
import GLCJetTaylorStepAddition

open Finset GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates Matrix
open GLCJet.FramedCurvature.Framed (Mat Vec standard connection rule)

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000

variable {m : Type} [Fintype m] [DecidableEq m]

def coordinateTransportRead (U V : Mat m) (n : ℕ) (a b : Fin 3) (v : Vec m) (i : m) :
    TripleCoordJet n := tripleEdgeCoord n a b
      (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n (transport U V n v i))

def coordinateTransportMatrix (U V : Mat m) (n : ℕ) (a b : Fin 3) :
    Matrix m m (TripleCoordJet n) := fun i j => coordinateTransportRead U V n a b (standard j) i

omit [DecidableEq m] in
theorem coordinate_transport_01_read (U V : Mat m) (n : ℕ) (v : Vec m) (k : m) :
    coordinateTransportRead U V n 0 1 v k =
      rectangular (n+1) (tripleStep n (.inl 0)) (tripleStep n (.inl 1))
        (fun i j => tripleSource n (coefficient U V (i,j) v k)) := by
  unfold coordinateTransportRead
  rw [transport_coordinate_rectangular, rectangular_ringHom, triple_edge_01_step, triple_edge_01_step]
  simp only [triple_edge_01_source]

omit [DecidableEq m] in
theorem coordinate_transport_12_read (U V : Mat m) (n : ℕ) (v : Vec m) (k : m) :
    coordinateTransportRead U V n 1 2 v k =
      rectangular (n+1) (tripleStep n (.inr 0)) (tripleStep n (.inr 1))
        (fun i j => tripleMiddle n (coefficient U V (i,j) v k)) := by
  unfold coordinateTransportRead
  rw [transport_coordinate_rectangular, rectangular_ringHom, triple_edge_12_step, triple_edge_12_step]
  simp only [triple_edge_12_source]

omit [DecidableEq m] in
theorem coordinate_transport_02_read (U V : Mat m) (n : ℕ) (v : Vec m) (k : m) :
    coordinateTransportRead U V n 0 2 v k =
      rectangular (n+1) (tripleStep n (.inl 0)+tripleStep n (.inr 0))
        (tripleStep n (.inl 1)+tripleStep n (.inr 1))
        (fun i j => tripleSource n (coefficient U V (i,j) v k)) := by
  unfold coordinateTransportRead
  rw [transport_coordinate_rectangular, rectangular_ringHom, triple_edge_02_step, triple_edge_02_step]
  simp only [triple_edge_02_source]

theorem coordinate_transport_01_linear_read (U V : Mat m) (n : ℕ) (v : Vec m) (i : m) :
    (∑ j : m, coordinateTransportMatrix U V n 0 1 i j * tripleMiddle n (v j)) =
      coordinateTransportRead U V n 0 1 v i := by
  let E := PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n
  let F := (tripleEdgeCoord n 0 1).comp E.toRingHom
  have h := congrArg F (jetTransportEquiv_read U V n v i)
  rw [jetTransportEquiv_apply, Matrix.mulVec, dotProduct, map_sum] at h
  simp_rw [map_mul] at h
  change _ = F (transport U V n v i)
  rw [← h]
  apply sum_congr rfl
  intro j _
  change coordinateTransportRead U V n 0 1 (standard j) i * tripleMiddle n (v j) =
    F (transport U V n (standard j) i) * F (Ideal.Quotient.mk _
      (PolyCoordinates.upper ℚ (Fin 2) (v j)))
  have e : E (Ideal.Quotient.mk _ (PolyCoordinates.upper ℚ (Fin 2) (v j))) =
      targetCoord n (v j) := by
    change PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n _ = _
    rw [PolyCoordinates.truncatedCoordinate_repr, PolyCoordinates.diagonalCoordinate_upper]
    rfl
  change _ = coordinateTransportRead U V n 0 1 (standard j) i *
    tripleEdgeCoord n 0 1 (E (Ideal.Quotient.mk _ (PolyCoordinates.upper ℚ (Fin 2) (v j))))
  rw [e,triple_edge_01_target]

omit [Fintype m] [DecidableEq m] in
theorem triple_steps_kill (n : ℕ) (a b : Fin 2 ⊕ Fin 2) (i j : ℕ)
    (h : n+1 ≤ i+j) : tripleStep n a ^ i * tripleStep n b ^ j = 0 := by
  rw [tripleStep,tripleStep,← map_pow,← map_pow,← map_mul]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply Ideal.pow_le_pow_right h
  rw [pow_add]
  exact Ideal.mul_mem_mul
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self a)) _)
    (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self b)) _)

end
end GLCJet.OrdinaryTransport
