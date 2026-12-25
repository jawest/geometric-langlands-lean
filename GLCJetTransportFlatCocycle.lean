import GLCJetTransportCocycleConvolution
import Mathlib.Algebra.Algebra.Rat

open Finset GLCJet.TripleCoordinates
open scoped GLCJet.TripleCoordinates Matrix
open GLCJet.FramedCurvature.Framed (Mat Vec standard connection rule)

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 270000

variable {m : Type} [Fintype m] [DecidableEq m]

theorem coordinate_transport_flat_cocycle (U V : Mat m) (n : ℕ)
    (h : GLCCurveFlat.Flat (connection U V) (rule U V)) :
    coordinateTransportMatrix U V n 0 1 * coordinateTransportMatrix U V n 1 2 =
      coordinateTransportMatrix U V n 0 2 := by
  ext a b
  rw [coordinate_transport_short_product]
  change _ = coordinateTransportRead U V n 0 2 (standard b) a
  rw [coordinate_transport_02_read, rectangular_step_addition _
    _ _ _ _ (triple_steps_kill n (.inl 0) (.inr 0)) (triple_steps_kill n (.inl 1) (.inr 1))]
  let F (i j k l : ℕ) :=
    ((i+k).choose i : TripleCoordJet n) * ((j+l).choose j : TripleCoordJet n) *
      tripleSource n (coefficient U V (i+k,j+l) (standard b) a) *
      (tripleStep n (.inl 0)^i * tripleStep n (.inl 1)^j) *
      (tripleStep n (.inr 0)^k * tripleStep n (.inr 1)^l)
  calc
    _ = ∑ l ∈ range (n+1), ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
        F i j k l := by
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      unfold F
      rw [transport_coefficient_compose_flat U V h, Pi.smul_apply, Algebra.smul_def, map_mul,
        RingHom.map_rat_algebraMap, map_mul]
      rfl
    _ = ∑ l ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i ∈ range (n+1), ∑ k ∈ range (n+1),
        F i j k l := by
      apply sum_congr rfl
      intro l _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
    _ = _ := sum_comm

/-- On the actual three-point jet of the rational polynomial plane,
the two short-edge pullbacks of flat transport multiply to the long edge. -/
theorem jet_transport_flat_cocycle (U V : Mat m) (n : ℕ)
    (h : GLCCurveFlat.Flat (connection U V) (rule U V)) :
    ((GLCJet.TripleChart.edgeJet ℚ B n 0 1).toRingHom.mapMatrix (jetTransportMatrix U V n)) *
      ((GLCJet.TripleChart.edgeJet ℚ B n 1 2).toRingHom.mapMatrix (jetTransportMatrix U V n)) =
      (GLCJet.TripleChart.edgeJet ℚ B n 0 2).toRingHom.mapMatrix (jetTransportMatrix U V n) := by
  let E := (jetEquiv ℚ (Fin 2) n).toRingHom.mapMatrix (m := m)
  have he (a b : Fin 3) :
      E ((GLCJet.TripleChart.edgeJet ℚ B n a b).toRingHom.mapMatrix (jetTransportMatrix U V n)) =
        coordinateTransportMatrix U V n a b := by
    ext i j
    change jetEquiv ℚ (Fin 2) n
      (GLCJet.TripleChart.edgeJet ℚ B n a b (transport U V n (standard j) i)) =
      coordinateTransportRead U V n a b (standard j) i
    let Q := PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n
    change _ = jetEquiv ℚ (Fin 2) n
      (GLCJet.TripleChart.edgeJet ℚ B n a b (Q.symm (Q (transport U V n (standard j) i))))
    rw [RingEquiv.symm_apply_apply]
  have hinj : Function.Injective E := by
    intro A B' hab
    ext i j
    apply (jetEquiv ℚ (Fin 2) n).injective
    exact congrArg (fun M : Matrix m m (TripleCoordJet n) => M i j) hab
  apply hinj
  rw [map_mul, he, he, he]
  exact coordinate_transport_flat_cocycle U V n h

end
end GLCJet.OrdinaryTransport
