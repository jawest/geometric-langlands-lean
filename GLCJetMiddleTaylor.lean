import GLCJetFirstTaylor
import GLCTriplePolynomialFaceMaps

open Algebra TensorProduct MvPolynomial
open GLCJet.PolyCoordinates
namespace GLCJet.TripleCoordinates.MiddleTaylor
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxRecDepth 2400
local notation "P" => GLCJet.PolyCoordinates.Taylor.A
local notation "D₂" => GLCJet.PolyCoordinates.Taylor.B
local notation "D₃" => D ℚ (Fin 2)

def rep (p : P) : D₂ :=
  C p + C (MvPolynomial.pderiv 0 p) * X 0 + C (MvPolynomial.pderiv 1 p) * X 1

theorem pair_remainder_mem (p : P) :
    lawRight ℚ (Fin 2) p - rep p ∈ (J ℚ (Fin 2))^2 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change GLCJet.PolyCoordinates.Taylor.q (lawRight ℚ (Fin 2) p - rep p) = 0
  rw [map_sub]
  change GLCJet.PolyCoordinates.Taylor.evaluate p - GLCJet.PolyCoordinates.Taylor.q (rep p) = 0
  rw [GLCJet.PolyCoordinates.Taylor.first_order]
  simp [rep, GLCJet.PolyCoordinates.Taylor.lin, GLCJet.PolyCoordinates.Taylor.c,
    GLCJet.PolyCoordinates.Taylor.z]

theorem face_right (i j : Fin 3) (a : P) :
    coordinateFace ℚ (Fin 2) i j (lawRight ℚ (Fin 2) a) =
      coordinates ℚ (Fin 2) (TripleChart.pointAt ℚ P j a) := by
  change coordinates ℚ (Fin 2) (TripleChart.edge ℚ P i j
    (inverseCoordinate ℚ (Fin 2) (lawRight ℚ (Fin 2) a))) = _
  have h := AlgHom.congr_fun (inverseCoordinate_right ℚ (Fin 2)) a
  change inverseCoordinate ℚ (Fin 2) (lawRight ℚ (Fin 2) a) = upper ℚ (Fin 2) a at h
  rw [h]
  congr 1
  change SecondDiagonal.twoMap ℚ P (TripleChart.pointAt ℚ P i) (TripleChart.pointAt ℚ P j)
    ((1:P) ⊗ₜ[ℚ] a) = _
  rw [SecondDiagonal.twoMap_tmul,map_one,one_mul]

theorem map_mid_ideal :
    Ideal.map (coordinateFace ℚ (Fin 2) 1 2).toRingHom (J ℚ (Fin 2)) ≤
      variableIdeal ℚ (Fin 2) := by
  apply Ideal.map_le_iff_le_comap.mpr
  change variablesIdeal ℚ (Fin 2) ≤ _
  rw [variablesIdeal,Ideal.span_le]
  rintro _ ⟨i,rfl⟩
  change coordinateFace ℚ (Fin 2) 1 2 (X i) ∈ variableIdeal ℚ (Fin 2)
  rw [face12_X]
  exact Ideal.subset_span (Set.mem_range_self _)

/-- Along the second edge the polynomial coefficients are evaluated at
the middle endpoint, and the remainder is quadratic in successive
difference coordinates. -/
theorem middle_remainder_mem (p : P) :
    right2 ℚ (Fin 2) p -
      (right1 ℚ (Fin 2) p +
        right1 ℚ (Fin 2) (MvPolynomial.pderiv 0 p) * (X (Sum.inr 0) : D₃) +
        right1 ℚ (Fin 2) (MvPolynomial.pderiv 1 p) * X (Sum.inr 1)) ∈
      (variableIdeal ℚ (Fin 2))^2 := by
  have h := Ideal.mem_map_of_mem (coordinateFace ℚ (Fin 2) 1 2).toRingHom (pair_remainder_mem p)
  rw [Ideal.map_pow] at h
  have h' := Ideal.pow_right_mono map_mid_ideal 2 h
  change coordinateFace ℚ (Fin 2) 1 2 (lawRight ℚ (Fin 2) p - rep p) ∈ _ at h'
  rw [map_sub,face_right] at h'
  change coordinates ℚ (Fin 2) (p2 ℚ (Fin 2) p) -
    coordinateFace ℚ (Fin 2) 1 2 (rep p) ∈ _ at h'
  simp only [eval_point2,rep,map_add,map_mul,face12_constant,face12_X] at h'
  exact h'

end
end GLCJet.TripleCoordinates.MiddleTaylor
