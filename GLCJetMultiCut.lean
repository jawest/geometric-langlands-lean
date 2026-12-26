import GLCJetMultiBasis

namespace GLCJet.MultiParts
open MvPolynomial PolyCoordinates CoefficientJet
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1400
set_option maxRecDepth 2500

variable (k : Type u) [CommRing k] (σ : Type v)
local notation "A" => P k σ
local notation "J" => LocalChart.Jets k A
local notation "L" => LocalChart.left k A
local notation "R" => LocalChart.right k A

def cut {m n : ℕ} (h : n ≤ m) : J m →ₐ[A] J n :=
  { Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := LocalChart.ideal k A) (Nat.succ_le_succ h)) with
    commutes' := fun _ => rfl }

theorem cut_left {m n : ℕ} (h : n ≤ m) (f : A) : cut k σ h (L m f) = L n f := rfl
theorem cut_right {m n : ℕ} (h : n ≤ m) (f : A) : cut k σ h (R m f) = R n f := rfl

theorem cut_word {m n : ℕ} (h : n ≤ m) (d : σ →₀ ℕ) :
    cut k σ h (word k σ m d) = word k σ n d := by
  simp only [word,Finsupp.prod,map_prod,map_pow,delta,map_sub,cut_left,cut_right]

variable [DecidableEq σ]
theorem read_left (n : ℕ) (d : Index σ n) (f : A) :
    read k σ n d (L n f) = if 0 = d.val then f else 0 := by
  change lowCoeff A σ (n+1) d.val (Nat.lt_succ_of_le d.property) (truncatedCoordinateEquiv k σ n (L n f)) = _
  rw [left_image]
  exact coeff_C d.val f

theorem read_right (n : ℕ) (d : Index σ n) (f : A) :
    read k σ n d (R n f) = MvPolynomial.coeff d.val (lawRight k σ f) := by
  change lowCoeff A σ (n+1) d.val (Nat.lt_succ_of_le d.property) (truncatedCoordinateEquiv k σ n (R n f)) = _
  rw [right_image]
  rfl

theorem read_cut {m n : ℕ} (h : n ≤ m) (d : Index σ n) (z : J m) :
    read k σ n d (cut k σ h z) = read k σ m ⟨d.val,d.property.trans h⟩ z := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

end
end GLCJet.MultiParts
