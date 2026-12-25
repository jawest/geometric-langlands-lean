import GLCJetTransportRestriction
import GLCJetFirstTaylorEndpoint

open Finset Function
namespace GLCJet.OrdinaryTransport
open GLCJet.DividedPower
open GLCJet.FramedCurvature.Framed (Mat Vec direction direction_smul)
open GLCJet.PolyCoordinates.Taylor (c z z_mul_z c_add c_mul)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 190000
variable {m : Type} [Fintype m]

theorem transport_first_coordinate (U V : Mat m) (v : Vec m) (j : m) :
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 1 (transport U V 1 v j) =
      c (v j) + c (direction 0 U v j) * z 0 + c (direction 1 V v j) * z 1 := by
  rw [transport_coordinate]
  change GLCJet.PolyCoordinates.Taylor.q (series U V (0+1) v j) = _
  rw [series_succ, series_zero, map_add]
  have h : Finset.antidiagonal 1 = {(1,0),(0,1)} := by decide
  unfold layer
  rw [h, Finset.sum_insert (show (1,0) ∉ ({(0,1)} : Finset (ℕ × ℕ)) by decide),
    Finset.sum_singleton]
  simp only [term, coefficient, covariant, weight_zero, Function.iterate_zero,
    Function.iterate_one, id_eq, one_smul, pow_zero, pow_one, one_mul, mul_one, map_add, map_mul]
  have hw : weight 1 = 1 := by norm_num [weight, Nat.factorial]
  simp only [hw, one_smul]
  change c (v j) + (c (direction 0 U v j) * z 0 + c (direction 1 V v j) * z 1) = _
  abel

/-- The first-order series has the target endpoint as scalar action. -/
theorem first_semilinear (U V : Mat m) (a : B) (v : Vec m) (j : m) :
    transport U V 1 (a • v) j =
      Ideal.Quotient.mk _ (PolyCoordinates.upper ℚ (Fin 2) a) * transport U V 1 v j := by
  apply (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 1).injective
  rw [map_mul, PolyCoordinates.Taylor.target_coordinate,
    transport_first_coordinate, transport_first_coordinate]
  rw [direction_smul, direction_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, c_add, c_mul,
    PolyCoordinates.Taylor.lin, add_mul, mul_add]
  have hz (u v : CoordJet 1) (i j : Fin 2) : u*z i*(v*z j) = 0 := by
    calc u*z i*(v*z j) = u*v*(z i*z j) := by ring
         _ = 0 := by rw [z_mul_z,mul_zero]
  simp only [hz,add_zero,zero_add]
  ring

end
end GLCJet.OrdinaryTransport
