import GLCJetAtlasCut

/-! Left coefficients move to the starting point of each edge.
In particular the 12 edge has left coordinates X+s. -/
namespace GLCJet.Atlas
open MvPolynomial MixedTripleCoordinates
open MultiParts (Index indices join join_degree join_eq)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1600
set_option maxRecDepth 2800

variable (k : Type u) [CommRing k] (σ : Type u) (B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]
local notation "J" => LocalChart.Jets k B
local notation "L" => LocalChart.left k B
local notation "R" => LocalChart.right k B
local notation "E" => TripleChart.edgeJet k B
local notation "F" => etaleTripleCoordinateEquiv k σ B
local notation "π" n => Ideal.Quotient.mk ((variablesIdeal σ B) ^ (n+1))

open EtalePolynomialFaces (edgeCoordinate)
open MixedPairCoordinates (etalePairCoordinateEquiv)
local instance triple (n : ℕ) : CommRing (TripleChart.Jets k B n) := inferInstance

theorem edge_left (n : ℕ) (b : B) :
    F n (E n 0 1 (L n b)) = (π n) (C b) := by
  rw [TripleChart.edgeJet_left]
  exact EtalePolynomialFaces.zero_endpoint_triple_coordinate k σ B n b

theorem edge_delta (n : ℕ) (r s : Fin 3) (i : σ) :
    F n (E n r s (delta k σ B n i)) =
      edgeCoordinate k σ B n r s (Ideal.Quotient.mk _ (X i)) := by
  rw [← delta_image k σ B n i]
  change _ = F n (E n r s ((etalePairCoordinateEquiv k σ B n).symm
    (etalePairCoordinateEquiv k σ B n (delta k σ B n i))))
  rw [RingEquiv.symm_apply_apply]

theorem edge_word (n : ℕ) (r s : Fin 3) (d : σ →₀ ℕ) (v : σ → D σ B)
    (h : ∀ i, F n (E n r s (delta k σ B n i)) = (π n) (v i)) :
    F n (E n r s (word k σ B n d)) = (π n) (d.prod fun i m => v i ^ m) := by
  simp only [word,Finsupp.prod,map_prod,map_pow,h]

theorem face01 (n : ℕ) (d : σ →₀ ℕ) :
    F n (E n 0 1 (word k σ B n d)) =
      (π n) (monomial (d.mapDomain Sum.inl) 1) := by
  rw [← rename_monomial Sum.inl d,monomial_eq,map_one,one_mul,map_finsuppProd]
  simp only [map_pow,rename_X]
  apply edge_word k σ B n 0 1 d (fun i => X (Sum.inl i))
  intro i
  rw [edge_delta]
  exact EtalePolynomialFaces.step_on_01 k σ B n i

theorem face12 (n : ℕ) (d : σ →₀ ℕ) :
    F n (E n 1 2 (word k σ B n d)) =
      (π n) (monomial (d.mapDomain Sum.inr) 1) := by
  rw [← rename_monomial Sum.inr d,monomial_eq,map_one,one_mul,map_finsuppProd]
  simp only [map_pow,rename_X]
  apply edge_word k σ B n 1 2 d (fun i => X (Sum.inr i))
  intro i
  rw [edge_delta]
  exact EtalePolynomialFaces.step_on_12 k σ B n i

theorem face02 (n : ℕ) (d : σ →₀ ℕ) :
    F n (E n 0 2 (word k σ B n d)) =
      (π n) (d.prod fun i m => (X (Sum.inl i) + X (Sum.inr i)) ^ m) := by
  apply edge_word k σ B n 0 2 d (fun i => X (Sum.inl i) + X (Sum.inr i))
  intro i
  rw [edge_delta]
  exact EtalePolynomialFaces.step_on_02 k σ B n i

def cutThree {m n : ℕ} (h : n ≤ m) :
    TripleChart.Jets k B m →+* TripleChart.Jets k B n :=
  Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := SecondDiagonal.totalIdeal k B)
    (Nat.succ_le_succ h))

theorem cut_edge {m n : ℕ} (h : n ≤ m) (r s : Fin 3) (z : J m) :
    cutThree k B h (E m r s z) = E n r s (cut k B h z) := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end
end GLCJet.Atlas
