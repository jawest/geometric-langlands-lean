import GLCJetSquareOrdered
import GLCJetTranslationFaces

/-! Compatible finite transports for a single direction on x = u² over ℚ. -/
namespace GLCJet.SquareChart.Direction
open Translation Finset KaehlerDifferential
open EtalePolynomialFaces (actualPair actualPairRestrict actualCocycle
  actual_etale_cocycle_first_jet_unique)
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1350
set_option synthInstance.maxHeartbeats 190000

variable {m : Type*} [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m B

def transport (U : M) (n : ℕ) : Matrix m m (actualPair ℚ B n) :=
  pair ℚ B n (chart x) (divided U)

theorem transport_cut (U : M) {e n : ℕ} (h : e ≤ n) :
    (actualPairRestrict ℚ B h).mapMatrix (transport U n) = transport U e :=
  pair_cut ℚ B h (chart x) (divided U)

theorem transport_unit (U : M) (n : ℕ) : IsUnit (transport U n) := by
  let f := Ideal.Quotient.mk (I^(n+1))
  have hi : (Ideal.map f I)^(n+1) = ⊥ := by
    rw [← Ideal.map_pow,Ideal.map_quotient_self]
  apply evaluate_unit (Ideal.map f I) n hi (LocalChart.left ℚ B n).toRingHom
    (LocalChart.right ℚ B n).toRingHom _ U
  have h := Ideal.mem_map_of_mem f (one_smul_sub_smul_one_mem_ideal ℚ u)
  rw [map_sub] at h
  exact h

/-- The finite cocycle is in the actual three-point quotient by the (n+1)st power. -/
theorem transport_all (U : M) (n : ℕ) :
    IsUnit (transport U n) ∧
    (actualPairRestrict ℚ B (Nat.zero_le n)).mapMatrix (transport U n) = 1 ∧
    actualCocycle ℚ B n (transport U n) := by
  refine ⟨transport_unit U n, normalized ℚ B n (chart x) (divided U) (by rw [divided]), ?_⟩
  apply Translation.cocycle ℚ B n (chart x) u (divided U)
  intro S _ J hJ f g hu t ht
  exact translated_product J n hJ f g hu U ht

theorem transport_first (U : M) {n : ℕ} (h : 1 ≤ n) :
    (actualPairRestrict ℚ B h).mapMatrix (transport U n) =
      1 + Diagonal.cotangentInclusion ℚ B (D ℚ B (chart x)) •
        (Diagonal.left ℚ B).mapMatrix U := by
  rw [transport_cut,transport,pair,sumAt,series]
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,pow_zero,one_smul,pow_one,
    divided_one,show divided U 0 = 1 from rfl,map_one]
  rw [← Diagonal.right_sub_left]
  rfl

theorem transport_unique (U : M) (n : ℕ) (hn : 1 ≤ n) :
    ∃! T : Matrix m m (actualPair ℚ B n), IsUnit T ∧
      (actualPairRestrict ℚ B (Nat.zero_le n)).mapMatrix T = 1 ∧
      actualCocycle ℚ B n T ∧
      (actualPairRestrict ℚ B hn).mapMatrix T =
        1 + Diagonal.cotangentInclusion ℚ B (D ℚ B (chart x)) •
          (Diagonal.left ℚ B).mapMatrix U := by
  obtain ⟨a,b,c⟩ := transport_all U n
  refine ⟨transport U n,⟨a,b,c,transport_first U hn⟩,?_⟩
  rintro T ⟨_,h0,hc,h1⟩
  letI : Algebra P B := chart.toAlgebra
  letI : IsScalarTower ℚ P B := tower
  letI : Algebra.FormallyEtale P B := formallyEtale
  exact actual_etale_cocycle_first_jet_unique ℚ (Fin 1) B n hn T (transport U n)
    hc c h0 b (h1.trans (transport_first U hn).symm)

end
end GLCJet.SquareChart.Direction
