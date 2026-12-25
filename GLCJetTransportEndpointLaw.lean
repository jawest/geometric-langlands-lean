import GLCJetTaylorActualEndpoint
import GLCJetTransportCoefficientProduct

open Finset
open GLCJet.FramedCurvature.Framed (Mat Vec)

namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 200000

variable {m : Type} [Fintype m]

theorem transport_coordinate_rectangular (U V : Mat m) (n : ℕ) (v : Vec m) (k : m) :
    PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n (transport U V n v k) =
      rectangular (n+1) (increment n 0) (increment n 1)
        (fun i j => sourceCoord n (coefficient U V (i,j) v k)) := by
  classical
  let box := range (n+1) ×ˢ range (n+1)
  let deg : ℕ × ℕ → ℕ := fun p => p.1 + p.2
  let f : ℕ × ℕ → CoordJet n := fun p => Ideal.Quotient.mk _ (term U V p v k)
  have fiber (d : ℕ) (hd : d ∈ range (n+1)) :
      box.filter (fun p => deg p = d) = antidiagonal d := by
    ext p
    simp only [box, deg, mem_filter, mem_product, mem_range, mem_antidiagonal] at hd ⊢
    omega
  have cut : (∑ p ∈ box.filter (fun p => deg p ∈ range (n+1)), f p) =
      ∑ p ∈ box, f p := by
    apply sum_subset (filter_subset _ _)
    intro p hp h
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply (Ideal.pow_le_pow_right (m := n+1) (n := deg p) ?_) (term_mem_pow U V p v k)
    simpa only [mem_filter, hp, true_and, mem_range, not_lt] using h
  rw [transport_coordinate]
  unfold series layer
  simp only [map_sum]
  change (∑ d ∈ range (n+1), ∑ p ∈ antidiagonal d, f p) = _
  calc
    _ = ∑ d ∈ range (n+1), ∑ p ∈ box.filter (fun p => deg p = d), f p := by
      apply sum_congr rfl
      intro d hd
      rw [fiber d hd]
    _ = ∑ p ∈ box.filter (fun p => deg p ∈ range (n+1)), f p :=
      sum_fiberwise_eq_sum_filter box (range (n+1)) deg f
    _ = ∑ p ∈ box, f p := cut
    _ = _ := by
      dsimp only [box]
      rw [sum_product, sum_comm]
      unfold rectangular finiteSeries
      simp_rw [Finset.sum_mul]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro i _
      simp only [f, term, Prod.fst, Prod.snd, map_mul, map_pow]
      change sourceCoord n (coefficient U V (i,j) v k) *
        (increment n 0 ^ i * increment n 1 ^ j) = _
      exact (mul_assoc _ _ _).symm

/-- A framed ordered covariant Taylor series respects scalar action at the
target endpoint, at every positive jet order. Flatness is not required. -/
theorem transport_target_semilinear_pos (U V : Mat m) (n : ℕ) (hn : 0 < n)
    (a : B) (v : Vec m) (k : m) :
    transport U V n (a • v) k =
      Ideal.Quotient.mk _ (PolyCoordinates.upper ℚ (Fin 2) a) * transport U V n v k := by
  apply (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n).injective
  rw [map_mul, transport_coordinate_rectangular, transport_coordinate_rectangular,
    PolyCoordinates.truncatedCoordinate_repr, PolyCoordinates.diagonalCoordinate_upper]
  change _ = targetCoord n a * _
  rw [← scalar_taylor_is_target n hn]
  change _ = rectangular (n+1) (increment n 0) (increment n 1)
    (fun i j => sourceCoord n (scalarCoefficient (i,j) a)) * _
  rw [rectangular_mul _ _ _ (increment_nilpotent n 0) (increment_nilpotent n 1)]
  apply congrArg (rectangular (n+1) (increment n 0) (increment n 1))
  funext i j
  rw [coefficient_smul]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]

theorem zero_target_is_source : targetCoord 0 = sourceCoord 0 := by
  apply MvPolynomial.ringHom_ext
  · intro q
    have h : (MvPolynomial.C q : B) = algebraMap ℚ B q := rfl
    rw [h, RingHom.map_rat_algebraMap, RingHom.map_rat_algebraMap]
  · intro i
    have h := increment_nilpotent 0 i
    simp only [Nat.zero_add, pow_one] at h
    rw [target_X, h, add_zero]

/-- Target semilinearity also holds at order zero, where the endpoints agree. -/
theorem transport_target_semilinear (U V : Mat m) (n : ℕ) (a : B) (v : Vec m) (k : m) :
    transport U V n (a • v) k =
      Ideal.Quotient.mk _ (PolyCoordinates.upper ℚ (Fin 2) a) * transport U V n v k := by
  cases n with
  | zero =>
    apply (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) 0).injective
    rw [map_mul, transport_zero, transport_zero,
      PolyCoordinates.truncatedCoordinate_left, PolyCoordinates.truncatedCoordinate_left,
      PolyCoordinates.truncatedCoordinate_repr, PolyCoordinates.diagonalCoordinate_upper]
    change sourceCoord 0 ((a • v) k) = targetCoord 0 a * sourceCoord 0 (v k)
    rw [zero_target_is_source, Pi.smul_apply, smul_eq_mul, map_mul]
  | succ n => exact transport_target_semilinear_pos U V (n+1) (Nat.succ_pos _) a v k

end
end GLCJet.OrdinaryTransport
