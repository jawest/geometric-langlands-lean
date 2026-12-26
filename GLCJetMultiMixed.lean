import GLCJetMultiFaces
import GLCJetMultiIndex

/-! Dual contraction along two short edges at bounded total order. -/
namespace GLCJet.MultiParts
open MvPolynomial TripleCoordinates CoefficientJet
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 1500
set_option maxRecDepth 2800
attribute [local instance] triple indices
variable (k : Type u) [CommRing k] (σ : Type v) [DecidableEq σ]
local notation "B" => A k σ
local notation "J" => LocalChart.Jets k B
local notation "L" => LocalChart.left k B
local notation "R" => LocalChart.right k B
local notation "E" => TripleChart.edgeJet k B
local notation "F" => jetEquiv k σ
local notation "T₃" => TripleChart.Jets k B

def mixed (n : ℕ) (d e : σ →₀ ℕ) (h : d.degree + e.degree ≤ n) : T₃ n →+ B :=
  (lowCoeff B (σ ⊕ σ) (n+1) (join d e)
    (by rw [join_degree]; exact Nat.lt_succ_of_le h)).toAddMonoidHom.comp
    (F n).toRingHom.toAddMonoidHom

theorem mixed_scalar (n : ℕ) (d e : σ →₀ ℕ) (h : d.degree + e.degree ≤ n)
    (b : B) (z : T₃ n) :
    mixed k σ n d e h (E n 0 1 (L n b) * z) = b * mixed k σ n d e h z := by
  let c := lowCoeff B (σ ⊕ σ) (n+1) (join d e)
    (by rw [join_degree]; exact Nat.lt_succ_of_le h)
  change c (F n (E n 0 1 (L n b) * z)) = b * c (F n z)
  rw [map_mul (F n),edge_left]
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (F n z)
  rw [← hp,← map_mul]
  exact coeff_C_mul _ b p

theorem mixed_word (n : ℕ) (d e : σ →₀ ℕ) (h : d.degree + e.degree ≤ n)
    (a c : σ →₀ ℕ) :
    mixed k σ n d e h (E n 0 1 (word k σ n a) * E n 1 2 (word k σ n c)) =
      if a = d ∧ c = e then 1 else 0 := by
  let l := lowCoeff B (σ ⊕ σ) (n+1) (join d e)
    (by rw [join_degree]; exact Nat.lt_succ_of_le h)
  change l (F n (E n 0 1 _ * E n 1 2 _)) = _
  rw [map_mul (F n),face01,face12,← map_mul,monomial_mul,one_mul]
  change coeff (join d e) (monomial (join a c) (1:B)) = _
  simp only [coeff_monomial,join_eq]

variable [Finite σ]

theorem first_word (n : ℕ) (d e : Index σ n) (h : d.val.degree + e.val.degree ≤ n)
    (y : J n) (c : Index σ n) :
    mixed k σ n d.val e.val h (E n 0 1 y * E n 1 2 (word k σ n c.val)) =
      if c = e then read k σ n d y else 0 := by
  conv_lhs => rw [← expand k σ n y]
  rw [map_sum (E n 0 1),Finset.sum_mul,map_sum]
  have term (a : Index σ n) (b : B) :
      mixed k σ n d.val e.val h (E n 0 1 (b • word k σ n a.val) *
        E n 1 2 (word k σ n c.val)) =
        if a = d ∧ c = e then b else 0 := by
    have hb : b • word k σ n a.val = L n b * word k σ n a.val := Algebra.smul_def b _
    rw [hb,map_mul (E n 0 1),mul_assoc,mixed_scalar,mixed_word]
    simp only [Subtype.val_inj,mul_ite,mul_one,mul_zero]
  simp only [term]
  by_cases hc : c = e <;> simp [hc]

theorem successive (n : ℕ) (d e : Index σ n) (h : d.val.degree + e.val.degree ≤ n)
    (y z : J n) :
    mixed k σ n d.val e.val h (E n 0 1 y * E n 1 2 z) =
      read k σ n d (y * R n (read k σ n e z)) := by
  have shift (a : Index σ n) (b : B) :
      E n 0 1 y * E n 1 2 (b • word k σ n a.val) =
        E n 0 1 (y * R n b) * E n 1 2 (word k σ n a.val) := by
    have hb : b • word k σ n a.val = L n b * word k σ n a.val := Algebra.smul_def b _
    rw [hb,map_mul (E n 1 2),map_mul (E n 0 1),TripleChart.edgeJet_left,
      TripleChart.edgeJet_right,mul_assoc]
  conv_lhs => rw [← expand k σ n z]
  rw [map_sum (E n 1 2),Finset.mul_sum,map_sum]
  simp only [shift,first_word]
  simp

end
end GLCJet.MultiParts
