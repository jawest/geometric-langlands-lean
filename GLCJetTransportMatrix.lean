import Mathlib.LinearAlgebra.Matrix.ToLin
import GLCJetMatrixNilpotent
import GLCJetTransportEndpointLaw
import GLCJetTransportRestriction
import GLCFramedCurvatureTest

open GLCJet.FramedCurvature.Framed (Mat Vec standard direction)
open scoped Matrix
namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000

variable {m : Type} [Fintype m] [DecidableEq m]

/-- Columns of the transport matrix are the Taylor transports of the
constant standard frame, read in the actual two-endpoint diagonal. -/
def jetTransportMatrix (U V : Mat m) (n : ℕ) : Matrix m m (Jet n) :=
  fun i j => transport U V n (standard j) i

def jetTransportPolynomialMatrix (U V : Mat m) (n : ℕ) : Matrix m m Differences :=
  fun i j => series U V n (standard j) i

theorem jetTransportPolynomialMatrix_sub_identity_mem (U V : Mat m) (n : ℕ) (i j : m) :
    (jetTransportPolynomialMatrix U V n - 1) i j ∈ DI := by
  have h := series_mod U V (a := 0) (Nat.zero_le n) (standard j) i
  rw [series_zero, pow_one] at h
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp at h
  suffices eq : (1 : Matrix m m Differences) i j = MvPolynomial.C (standard j i) by
    rw [Matrix.sub_apply, eq]
    exact h
  by_cases e : j = i
  · subst j
    simp [standard, Pi.single_apply]
  · simp [standard, Pi.single_apply, Matrix.one_apply, e, Ne.symm e]

theorem jetTransportMatrix_isUnit (U V : Mat m) (n : ℕ) :
    IsUnit (jetTransportMatrix U V n) := by
  let q : Differences →+* CoordJet n := Ideal.Quotient.mk _
  let E := PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n
  have h :=
    jet_matrix_one_add_isUnit DI (jetTransportPolynomialMatrix U V n - 1)
      (jetTransportPolynomialMatrix_sub_identity_mem U V n) n
  change IsUnit (1 + q.mapMatrix (jetTransportPolynomialMatrix U V n - 1)) at h
  rw [map_sub, map_one, add_sub_cancel] at h
  have eq : E.toRingHom.mapMatrix (jetTransportMatrix U V n) =
      q.mapMatrix (jetTransportPolynomialMatrix U V n) := by
    ext i j
    exact transport_coordinate U V n (standard j) i
  have hs := h.map (E.symm.toRingHom.mapMatrix (m := m))
  rw [← eq] at hs
  convert hs using 1
  ext i j
  exact (RingEquiv.symm_apply_apply E _).symm

/-- The matrix of Taylor-translated basis elements gives an isomorphism
of the free coordinate modules over the jet ring. No flatness is assumed. -/
def jetTransportEquiv (U V : Mat m) (n : ℕ) : (m → Jet n) ≃ₗ[Jet n] m → Jet n := by
  let u := (jetTransportMatrix_isUnit U V n).unit
  have h : (u : Matrix m m (Jet n)) = jetTransportMatrix U V n :=
    (jetTransportMatrix_isUnit U V n).unit_spec
  exact Matrix.toLin'OfInv
    (M := ((u⁻¹ : (Matrix m m (Jet n))ˣ) : Matrix m m (Jet n)))
    (M' := jetTransportMatrix U V n)
    (by rw [← h]; exact u.inv_val) (by rw [← h]; exact u.val_inv)

theorem jetTransportEquiv_apply (U V : Mat m) (n : ℕ) (a : m → Jet n) :
    jetTransportEquiv U V n a = jetTransportMatrix U V n *ᵥ a := rfl

omit [DecidableEq m] in
theorem transport_sum (U V : Mat m) (n : ℕ) {ι : Type*} (s : Finset ι)
    (v : ι → Vec m) (i : m) :
    transport U V n (∑ j ∈ s, v j) i = ∑ j ∈ s, transport U V n (v j) i := by
  apply (PolyCoordinates.truncatedCoordinateEquiv ℚ (Fin 2) n).injective
  rw [map_sum, transport_coordinate_rectangular]
  simp_rw [transport_coordinate_rectangular]
  have h (p : ℕ × ℕ) :
      coefficient U V p (∑ j ∈ s, v j) = ∑ j ∈ s, coefficient U V p (v j) := by
    simp only [coefficient, covariant_sum]
  simp_rw [h, Finset.sum_apply, map_sum, rectangular, finiteSeries, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

/-- On the original module the linear equivalence recovers the actual
Taylor series, inserting input coefficients at the target endpoint. -/
theorem jetTransportEquiv_read (U V : Mat m) (n : ℕ) (v : Vec m) (i : m) :
    jetTransportEquiv U V n (fun j =>
      Ideal.Quotient.mk _ (PolyCoordinates.upper ℚ (Fin 2) (v j))) i =
      transport U V n v i := by
  classical
  have expand : (∑ j : m, v j • standard j) = v := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp [standard, Pi.smul_apply]
    · intro j _ h
      simp [standard, Pi.smul_apply, Pi.single_apply, h]
    · simp
  have h := transport_sum U V n Finset.univ (fun j => v j • standard j) i
  rw [expand] at h
  rw [jetTransportEquiv_apply, Matrix.mulVec, dotProduct, h]
  apply Finset.sum_congr rfl
  intro j _
  rw [transport_target_semilinear, mul_comm]
  rfl

theorem jetTransportMatrix_restrict (U V : Mat m) {a b : ℕ} (h : a ≤ b) :
    (PolyCoordinates.jetRestrict ℚ (Fin 2) h).mapMatrix (jetTransportMatrix U V b) =
      jetTransportMatrix U V a := by
  ext i j
  exact transport_restrict U V h (standard j) i

end
end GLCJet.OrdinaryTransport
