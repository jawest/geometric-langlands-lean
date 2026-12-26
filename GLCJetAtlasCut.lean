import GLCJetAtlasBasis

namespace GLCJet.Atlas
open MvPolynomial MixedPairCoordinates CoefficientJet
open MultiParts (Index indices join join_degree join_eq)
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1400
set_option maxRecDepth 2500

variable (k : Type u) [CommRing k] (σ : Type u) (B : Type u) [CommRing B] [Algebra k B]
variable [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
variable [Algebra.FormallyEtale (MvPolynomial σ k) B]
local notation "J" => LocalChart.Jets k B
local notation "L" => LocalChart.left k B
local notation "R" => LocalChart.right k B

def cut {m n : ℕ} (h : n ≤ m) : J m →ₐ[B] J n :=
  { Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := LocalChart.ideal k B) (Nat.succ_le_succ h)) with
    commutes' := fun _ => rfl }

theorem cut_left {m n : ℕ} (h : n ≤ m) (f : B) : cut k B h (L m f) = L n f := rfl
theorem cut_right {m n : ℕ} (h : n ≤ m) (f : B) : cut k B h (R m f) = R n f := rfl

omit [IsScalarTower k (MvPolynomial σ k) B] [Algebra.FormallyEtale (MvPolynomial σ k) B] in
theorem cut_word {m n : ℕ} (h : n ≤ m) (d : σ →₀ ℕ) :
    cut k B h (word k σ B m d) = word k σ B n d := by
  simp only [word,Finsupp.prod,map_prod,map_pow,delta,map_sub,cut_left,cut_right]

variable [DecidableEq σ]
theorem read_left (n : ℕ) (d : Index σ n) (f : B) :
    read k σ B n d (L n f) = if 0 = d.val then f else 0 := by
  change lowCoeff B σ (n+1) d.val (Nat.lt_succ_of_le d.property) (etalePairCoordinateEquiv k σ B n (L n f)) = _
  rw [left_image]
  exact coeff_C d.val f

theorem read_cut {m n : ℕ} (h : n ≤ m) (d : Index σ n) (z : J m) :
    read k σ B n d (cut k B h z) = read k σ B m ⟨d.val,d.property.trans h⟩ z := by
  change lowCoeff B σ (n+1) d.val (Nat.lt_succ_of_le d.property)
    (etalePairCoordinateEquiv k σ B n
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.succ_le_succ h)) z)) = _
  rw [← etalePairCoordinate_restrict k σ B h]
  change _ = lowCoeff B σ (m+1) d.val (Nat.lt_succ_of_le (d.property.trans h))
    (etalePairCoordinateEquiv k σ B m z)
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (etalePairCoordinateEquiv k σ B m z)
  rw [← hp]
  rfl

end
end GLCJet.Atlas
