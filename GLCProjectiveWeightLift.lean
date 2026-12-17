import GLCProjectiveWeightDifferential

/-! Explicit division-free lifts of both Čech differences on the Laurent basis. The weight-zero function lifts to the infinity chart. The weight-zero form is retained as residue. -/

namespace GLC1.ProjectiveLine.Weight
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial
open LaurentPolynomial (T invert)
variable (R : Type u) [CommRing R]
local notation "P" => (R[X] × R[X])
local notation "L" => LaurentPolynomial R

def firstMode (n : ℤ) : P :=
  if 0 < n then (-X ^ n.toNat,0) else (0,X ^ (-n).toNat)

def secondMode (n : ℤ) : P :=
  if 0 < n then (-X ^ (n.toNat - 1),0) else
    if n < 0 then (0,X ^ ((-n).toNat - 1)) else 0

def lift₀ : L →ₗ[R] P := Finsupp.linearCombination R (firstMode R)
def lift₁ : L →ₗ[R] P := Finsupp.linearCombination R (secondMode R)

theorem lift₀_T (n : ℤ) : lift₀ R (T n) = firstMode R n :=
  (Finsupp.linearCombination_single R (v := firstMode R) 1 n).trans (one_smul R _)

theorem lift₁_T (n : ℤ) : lift₁ R (T n) = secondMode R n :=
  (Finsupp.linearCombination_single R (v := secondMode R) 1 n).trans (one_smul R _)

theorem first_delta (n : ℤ) : delta R (firstMode R n) = T n := by
  by_cases h : 0 < n
  · simp only [firstMode, if_pos h, delta_apply, map_neg, toLaurent_X_pow,
      Int.toNat_of_nonneg h.le, map_zero, zero_sub, neg_neg]
  · simp only [firstMode, if_neg h, delta_apply, toLaurent_X_pow,
      Int.toNat_of_nonneg (show 0 ≤ -n by omega), LaurentPolynomial.invert_T, neg_neg,
      map_zero, sub_zero]

theorem first_anchor (n : ℤ) : anchor R (firstMode R n) = 0 := by
  change (firstMode R n).1.coeff 0 = 0
  by_cases h : 0 < n
  · simp [firstMode, h, coeff_X_pow, show 0 ≠ n.toNat by omega]
  · simp [firstMode, h]

theorem second_shift (n : ℤ) (h : n ≠ 0) :
    shift R (secondMode R n) = firstMode R n := by
  change ((secondMode R n).1 * X, (secondMode R n).2 * X) = _
  rcases lt_or_gt_of_ne h with hn | hn
  · simp only [secondMode, firstMode, if_neg (show ¬0 < n by omega), if_pos hn, zero_mul,
      ← pow_succ, show (-n).toNat - 1 + 1 = (-n).toNat by omega]
  · simp only [secondMode, firstMode, if_pos hn, zero_mul, neg_mul, ← pow_succ,
      show n.toNat - 1 + 1 = n.toNat by omega]

theorem second_delta (n : ℤ) :
    forms R (secondMode R n) = T n - pole R (res R (T n)) := by
  by_cases h : n = 0
  · subst n
    have e : res R (T 0) = 1 := Finsupp.single_eq_same
    rw [e, show secondMode R 0 = 0 by simp [secondMode], map_zero, pole_apply,
      map_one, LaurentPolynomial.T_zero, sub_self]
  · have e : res R (T n) = 0 := Finsupp.single_eq_of_ne h
    rw [e, map_zero, sub_zero]
    exact (congrArg (delta R) (second_shift R n h)).trans (first_delta R n)

theorem split₀ (x : L) : delta R (lift₀ R x) = x ∧ anchor R (lift₀ R x) = 0 := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb => rw [map_add, map_add, ha.1, hb.1, map_add, ha.2, hb.2, zero_add]; exact ⟨rfl,rfl⟩
  | C_mul_T m a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, lift₀_T, map_smul, first_delta,
      map_smul, first_anchor, smul_zero]
    exact ⟨rfl,rfl⟩

theorem split₁ (x : L) : forms R (lift₁ R x) = x - pole R (res R x) := by
  induction x using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add]
    abel
  | C_mul_T m a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, lift₁_T, map_smul, second_delta,
      smul_sub, map_smul, map_smul]

end
end GLC1.ProjectiveLine.Weight
