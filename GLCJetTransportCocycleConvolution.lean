import GLCJetTransportCocycleRead

open Finset
open scoped GLCJet.TripleCoordinates Matrix
open GLCJet.FramedCurvature.Framed (Mat Vec standard connection rule)

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 260000

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Pulling the second edge back to the true midpoint and multiplying
the two transports is composition on the divided covariant coefficients. -/
theorem coordinate_transport_short_product (U V : Mat m) (n : ℕ) (a b : m) :
    (coordinateTransportMatrix U V n 0 1 * coordinateTransportMatrix U V n 1 2) a b =
      ∑ l ∈ range (n+1), ∑ k ∈ range (n+1), ∑ j ∈ range (n+1), ∑ i ∈ range (n+1),
        tripleSource n
          (coefficient U V (i,j) (coefficient U V (k,l) (standard b)) a) *
          (tripleStep n (.inl 0)^i * tripleStep n (.inl 1)^j) *
          (tripleStep n (.inr 0)^k * tripleStep n (.inr 1)^l) := by
  let p := tripleStep n (.inl 0)
  let q := tripleStep n (.inl 1)
  let s := tripleStep n (.inr 0)
  let t := tripleStep n (.inr 1)
  let M := coordinateTransportMatrix U V n 0 1
  let f (k l : ℕ) := coefficient U V (k,l) (standard b)
  have entry (c : m) : coordinateTransportMatrix U V n 1 2 c b =
      rectangular (n+1) s t (fun k l => tripleMiddle n (f k l c)) :=
    coordinate_transport_12_read U V n (standard b) c
  calc
    _ = ∑ c : m, M a c * rectangular (n+1) s t (fun k l => tripleMiddle n (f k l c)) := by
      rw [Matrix.mul_apply]
      simp only [entry]
      rfl
    _ = ∑ l ∈ range (n+1), ∑ k ∈ range (n+1),
          (∑ c : m, M a c * tripleMiddle n (f k l c)) * s^k * t^l := by
      simp only [rectangular, finiteSeries]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro l _
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro c _
      ring
    _ = _ := by
      dsimp only [M]
      simp_rw [coordinate_transport_01_linear_read U V n, coordinate_transport_01_read,
        rectangular, finiteSeries, Finset.sum_mul]
      apply sum_congr rfl
      intro l _
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      change _ =
        tripleSource n (coefficient U V (i,j) (f k l) a) * (p^i * q^j) * (s^k * t^l)
      ring

end
end GLCJet.OrdinaryTransport
