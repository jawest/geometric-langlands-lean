import GLCJetDualBasis
namespace GLCJet.PolynomialLine.Action.Dual
open CoefficientJet PolyCoordinates MvPolynomial Finset
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800
set_option maxRecDepth 3000

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
open scoped TripleCoordinates
local instance triple (n : ℕ) : CommRing (TripleChart.Jets ℚ B n) := TripleCoordinates.tripleJetRing ℚ (Fin 1) n
local notation "T" => TripleChart.Jets ℚ B
local notation "E" => TripleChart.edgeJet ℚ B
local notation "F" => TripleCoordinates.jetEquiv ℚ (Fin 1)
local notation "S" => (Fin 1 ⊕ Fin 1)

def exponent (i j : ℕ) : S →₀ ℕ :=
  Finsupp.single (Sum.inl 0) i + Finsupp.single (Sum.inr 0) j

theorem exponent_eq (u v i j : ℕ) :
    exponent u v = exponent i j ↔ u = i ∧ v = j := by
  constructor
  · intro h
    constructor
    · simpa [exponent] using DFunLike.congr_fun h (Sum.inl 0)
    · simpa [exponent] using DFunLike.congr_fun h (Sum.inr 0)
  · rintro ⟨rfl,rfl⟩; rfl

/-- Coefficient of the two successive increments in the total-order quotient. -/
def mixed (n i j : ℕ) (h : i+j ≤ n) : T n →+ B :=
  (lowCoeff B S (n+1) (exponent i j)
    (by rw [exponent,Finsupp.degree_add,Finsupp.degree_single,Finsupp.degree_single]
        exact Nat.lt_succ_of_le h)).toAddMonoidHom.comp (F n).toRingHom.toAddMonoidHom

theorem first_jump (n : ℕ) :
    F n (E n 0 1 (jump n)) = Ideal.Quotient.mk _ (X (Sum.inl 0)) := by
  rw [jump,LocalChart.right,LocalChart.left,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact TripleCoordinates.read01 ℚ (Fin 1) n 0

theorem last_jump (n : ℕ) :
    F n (E n 1 2 (jump n)) = Ideal.Quotient.mk _ (X (Sum.inr 0)) := by
  rw [jump,LocalChart.right,LocalChart.left,AlgHom.comp_apply,AlgHom.comp_apply,← map_sub]
  exact TripleCoordinates.read12 ℚ (Fin 1) n 0

theorem mixed_power (n i j : ℕ) (h : i+j ≤ n) (u v : ℕ) (b : B) :
    mixed n i j h (E n 0 1 (b • jump n ^ u) * E n 1 2 (jump n ^ v)) =
      if u = i ∧ v = j then b else 0 := by
  have hb : F n (E n 0 1 (L n b)) = Ideal.Quotient.mk _ (C b) := by
    rw [TripleChart.edgeJet_left]
    exact congrArg (Ideal.Quotient.mk _) (TripleCoordinates.eval_point0 ℚ (Fin 1) b)
  let c := lowCoeff B S (n+1) (exponent i j)
    (by rw [exponent,Finsupp.degree_add,Finsupp.degree_single,Finsupp.degree_single]
        exact Nat.lt_succ_of_le h)
  change c (F n (E n 0 1 _ * E n 1 2 _)) = _
  rw [smul_eq,map_mul (E n 0 1),map_pow (E n 0 1),map_pow (E n 1 2),
    map_mul (F n),map_mul (F n),map_pow (F n),map_pow (F n),hb,first_jump,last_jump,
    ← map_pow,← map_pow,← map_mul,← map_mul]
  change MvPolynomial.coeff (exponent i j)
    (C b * X (Sum.inl 0) ^ u * X (Sum.inr 0) ^ v) = _
  rw [mul_assoc,coeff_C_mul,X_pow_eq_monomial,X_pow_eq_monomial,monomial_mul,mul_one,
    coeff_monomial]
  change b * (if exponent u v = exponent i j then 1 else 0) = _
  simp only [exponent_eq,mul_ite,mul_one,mul_zero]


theorem mixed_scalar (n i j : ℕ) (h : i+j ≤ n) (b : B) (z : T n) :
    mixed n i j h (E n 0 1 (L n b) * z) = b * mixed n i j h z := by
  have hb : F n (E n 0 1 (L n b)) = Ideal.Quotient.mk _ (C b) := by
    rw [TripleChart.edgeJet_left]
    exact congrArg (Ideal.Quotient.mk _) (TripleCoordinates.eval_point0 ℚ (Fin 1) b)
  let c := lowCoeff B S (n+1) (exponent i j)
    (by rw [exponent,Finsupp.degree_add,Finsupp.degree_single,Finsupp.degree_single]
        exact Nat.lt_succ_of_le h)
  change c (F n (E n 0 1 _ * z)) = b * c (F n z)
  obtain ⟨p,hp⟩ := Ideal.Quotient.mk_surjective (F n z)
  rw [map_mul (F n),hb,← hp,← map_mul]
  exact coeff_C_mul _ _ _

theorem mixed_first (n : ℕ) (i j : Fin (n+1)) (h : i.val+j.val ≤ n)
    (z : J n) (v : Fin (n+1)) :
    mixed n i.val j.val h (E n 0 1 z * E n 1 2 (jump n ^ v.val)) =
      if v = j then readAt n i z else 0 := by
  conv_lhs => rw [← expansion n z]
  rw [map_sum (E n 0 1),sum_mul,map_sum]
  simp only [mixed_power,Fin.val_inj]
  by_cases hv : v = j <;> simp [hv]

local notation "P" => LocalChart.right ℚ B

theorem successive (n : ℕ) (i j : Fin (n+1)) (h : i.val+j.val ≤ n)
    (y z : J n) :
    mixed n i.val j.val h (E n 0 1 y * E n 1 2 z) =
      readAt n i (y * P n (readAt n j z)) := by
  have shift (v : Fin (n+1)) :
      E n 0 1 y * E n 1 2 (readAt n v z • jump n ^ v.val) =
        E n 0 1 (y * P n (readAt n v z)) * E n 1 2 (jump n ^ v.val) := by
    rw [smul_eq,map_mul (E n 1 2),map_mul (E n 0 1),TripleChart.edgeJet_left,
      TripleChart.edgeJet_right,mul_assoc]
  conv_lhs => rw [← expansion n z]
  rw [map_sum (E n 1 2),mul_sum,map_sum]
  simp only [shift,mixed_first]
  simp

end
end GLCJet.PolynomialLine.Action.Dual
