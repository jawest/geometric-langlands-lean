import GLC1TorusResidue

/-!
# Inverting the half-residue connection on the punctured line over ℚ

In the frame dX/X the eigenvalue on X^(i-n) is 1/2 − (n − i).
Divide on the finite support of a numerator after clearing denominators.
-/

set_option warningAsError true

open GLCAffineOperator Polynomial

namespace GLC1.Torus.PuncturedLine

noncomputable section

local notation "S₀" => AwayX ℚ
local notation "x₀" => algebraMap ℚ[X] (AwayX ℚ) (X : ℚ[X])
local notation "u₀" => IsLocalization.Away.invSelf (S := AwayX ℚ) (X : ℚ[X])
local notation "∇" => residueConnection (1 / 2 : ℚ)

/-- Coefficient of a one-form relative to dX/X. -/
def logCoeff : Ω[S₀⁄ℚ] →ₗ[ℚ] S₀ :=
  (LinearMap.mulLeft ℚ x₀).comp ((kaehlerEquiv ℚ).toLinearMap.restrictScalars ℚ)

/-- The logarithmic coefficient at residue r has weight r + i − n on X^(i-n). -/
theorem residue_logCoeff_monomial (r : ℚ) (i n : ℕ) :
    logCoeff (residueConnection r (x₀ ^ i * u₀ ^ n)) =
      (r - ((n : ℚ) - i)) • (x₀ ^ i * u₀ ^ n) := by
  let m := x₀ ^ i * u₀ ^ n
  have h := (residue_zero_iff_euler ((n : ℚ) - i) m).mp
    ((residue_monomial_iff _ i n).mpr (by rw [add_comm, sub_add_cancel]))
  change x₀ * kaehlerEquiv ℚ (residueConnection r m) = _
  rw [residueConnection_apply, map_add, kaehlerEquiv_D, map_smul, map_smul,
    kaehlerEquiv_D, derivAwayX_apply_X, smul_eq_mul, smul_eq_mul, mul_one, mul_add,
    mul_left_comm x₀ m, mul_left_comm x₀, IsLocalization.Away.mul_invSelf, mul_one,
    eq_neg_of_add_eq_zero_left h, add_comm, ← sub_eq_add_neg, ← mul_sub, ← map_sub,
    mul_comm, Algebra.smul_def]

theorem half_monomial (i n : ℕ) :
    logCoeff (∇ (x₀ ^ i * u₀ ^ n)) =
      (1 / 2 - ((n : ℚ) - i)) • (x₀ ^ i * u₀ ^ n) :=
  residue_logCoeff_monomial (1 / 2) i n

/-- Divide the coefficients of p/X^n by their logarithmic weights on the support. -/
def residuePrimitive (r : ℚ) (p : ℚ[X]) (n : ℕ) : S₀ :=
  ∑ i ∈ p.support, (p.coeff i / (r - ((n : ℚ) - i))) • (x₀ ^ i * u₀ ^ n)

theorem residuePrimitive_spec (r : ℚ) (p : ℚ[X]) (n : ℕ)
    (h : ∀ i ∈ p.support, r - ((n : ℚ) - i) ≠ 0) :
    logCoeff (residueConnection r (residuePrimitive r p n)) = algebraMap ℚ[X] S₀ p * u₀ ^ n := by
  unfold residuePrimitive
  rw [map_sum, map_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, map_smul, residue_logCoeff_monomial, smul_smul, div_mul_cancel₀ _ (h i hi),
    Algebra.smul_def, map_mul, map_pow, mul_assoc, IsScalarTower.algebraMap_apply ℚ ℚ[X] S₀]
  rfl

/-- A primitive for a form whose logarithmic coefficient is p/X^n. -/
def halfPrimitive (p : ℚ[X]) (n : ℕ) : S₀ :=
  residuePrimitive (1 / 2) p n

theorem halfPrimitive_spec (p : ℚ[X]) (n : ℕ) :
    logCoeff (∇ (halfPrimitive p n)) = algebraMap ℚ[X] S₀ p * u₀ ^ n := by
  apply residuePrimitive_spec
  intro i _
  apply sub_ne_zero.mpr
  have hn := (ker_residue_eq_bot_iff _).mp ker_residue_half ((n : ℤ) - i)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hn
  exact Ne.symm hn

/-- Every Laurent one-form has a unique Laurent primitive at nonintegral residue. -/
theorem residue_bijective_of_nonintegral (r : ℚ) (hr : ∀ z : ℤ, (z : ℚ) ≠ r) :
    Function.Bijective (residueConnection r) := by
  refine ⟨LinearMap.ker_eq_bot.mp ((ker_residue_eq_bot_iff r).mpr hr), ?_⟩
  intro ω
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (X : ℚ[X]) (logCoeff ω)
  refine ⟨residuePrimitive r p n, ?_⟩
  apply (kaehlerEquiv ℚ).injective
  apply (IsLocalization.Away.algebraMap_isUnit (S := S₀) (X : ℚ[X])).mul_right_inj.mp
  change logCoeff (residueConnection r (residuePrimitive r p n)) = logCoeff ω
  rw [residuePrimitive_spec, ← hp, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf,
    one_pow, mul_one]
  intro i _
  apply sub_ne_zero.mpr
  have hn := hr ((n : ℤ) - i)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at hn
  exact Ne.symm hn

/-- The Laurent connection is bijective precisely at nonintegral residue. -/
theorem residue_bijective_iff (r : ℚ) :
    Function.Bijective (residueConnection r) ↔ ∀ z : ℤ, (z : ℚ) ≠ r :=
  ⟨fun h => (ker_residue_eq_bot_iff r).mp (LinearMap.ker_eq_bot.mpr h.1),
    residue_bijective_of_nonintegral r⟩

theorem half_bijective : Function.Bijective ∇ :=
  residue_bijective_of_nonintegral (1 / 2) ((ker_residue_eq_bot_iff _).mp ker_residue_half)

end

end GLC1.Torus.PuncturedLine
