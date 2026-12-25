import GLCJetTransportConstruction

open Finset
namespace GLCJet.OrdinaryTransport
open GLCJet.FramedCurvature.Framed (Mat Vec)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
variable {m : Type} [Fintype m]

theorem series_mod (U V : Mat m) {a b : ℕ} (h : a ≤ b) (z : Vec m) (j : m) :
    (Ideal.Quotient.mk (DI^(a+1))) (series U V b z j) =
      (Ideal.Quotient.mk (DI^(a+1))) (series U V a z j) := by
  simp only [series, map_sum]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro d _ hd
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  have had : a+1 ≤ d := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hd)
  exact (Ideal.pow_le_pow_right had) (layer_mem_pow U V d z j)

theorem transport_restrict (U V : Mat m) {a b : ℕ} (h : a ≤ b) (z : Vec m) (j : m) :
    PolyCoordinates.jetRestrict ℚ (Fin 2) h (transport U V b z j) = transport U V a z j := by
  apply (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) a).injective
  have hn := DFunLike.congr_fun (PolyCoordinates.restrict_coordinate ℚ (Fin 2) h)
    (transport U V b z j)
  change PolyCoordinates.variableRestrict ℚ (Fin 2) h
     (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) b (transport U V b z j)) =
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) a
     (PolyCoordinates.jetRestrict ℚ (Fin 2) h (transport U V b z j)) at hn
  rw [← hn, transport_coordinate, transport_coordinate]
  exact series_mod U V h z j

end
end GLCJet.OrdinaryTransport
