import GLC1TorusResidue
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Laurent primitives and resonance on the punctured line over ℚ

In the frame dX/X the eigenvalue on X^(i-n) is r − (n − i).
Division on the finite support works at nonintegral residues, including 1/2.
At integral residue z the coefficient at exponent −z obstructs a primitive.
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

/-- At residue z, project to exponent −z using the canonical localization
equivalence. The definition makes no choice of a numerator or denominator. -/
def resonantCoeff (z : ℤ) : S₀ →ₗ[ℚ] ℚ :=
  (Finsupp.lapply (-z)).comp
    ((IsLocalization.algEquiv (Submonoid.powers (X : ℚ[X])) S₀
      (LaurentPolynomial ℚ)).toLinearEquiv.toLinearMap.restrictScalars ℚ)

/-- Compute the projection from any representative p/X^n. -/
theorem resonantCoeff_fraction (z : ℤ) (s : S₀) (n : ℕ) (p : ℚ[X])
    (hp : s * x₀ ^ n = algebraMap ℚ[X] S₀ p) :
    resonantCoeff z s =
      (p.toLaurent * LaurentPolynomial.T (-(n : ℤ)) : ℤ →₀ ℚ) (-z) := by
  let e := IsLocalization.algEquiv (Submonoid.powers (X : ℚ[X])) S₀ (LaurentPolynomial ℚ)
  have h := congrArg e hp
  rw [map_mul, ← map_pow, e.commutes, e.commutes, LaurentPolynomial.algebraMap_X_pow,
    LaurentPolynomial.algebraMap_eq_toLaurent] at h
  change (e s : ℤ →₀ ℚ) (-z) = _
  rw [← h, LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]

theorem resonantCoeff_monomial (z : ℤ) (i n : ℕ) :
    resonantCoeff z (x₀ ^ i * u₀ ^ n) = if (i : ℤ) - n = -z then 1 else 0 := by
  have h : x₀ ^ i * u₀ ^ n * x₀ ^ n = algebraMap ℚ[X] S₀ (X ^ i) := by
    rw [mul_assoc, ← mul_pow, mul_comm u₀, IsLocalization.Away.mul_invSelf, one_pow,
      mul_one, map_pow]
  rw [resonantCoeff_fraction z _ n _ h, toLaurent_X_pow, ← LaurentPolynomial.T_add,
    ← sub_eq_add_neg, LaurentPolynomial.T, Finsupp.single_apply]

/-- No image has a resonant term in the frame dX/X. -/
theorem resonantCoeff_image (z : ℤ) (s : S₀) :
    resonantCoeff z (logCoeff (residueConnection (z : ℚ) s)) = 0 := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (X : ℚ[X]) s
  have hs : s = ∑ i ∈ p.support, p.coeff i • (x₀ ^ i * u₀ ^ n) := by
    calc
      s = algebraMap ℚ[X] S₀ p * u₀ ^ n := by
        rw [← hp, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      _ = _ := by
        conv_lhs => rw [p.as_sum_support_C_mul_X_pow, map_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.smul_def, map_mul, map_pow, mul_assoc,
          IsScalarTower.algebraMap_apply ℚ ℚ[X] S₀]
        rfl
  rw [hs, map_sum, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, map_smul, residue_logCoeff_monomial, map_smul, map_smul,
    resonantCoeff_monomial]
  split_ifs with h
  · have hz : (z : ℚ) = (n : ℚ) - i := by
      exact_mod_cast (show z = (n : ℤ) - i by omega)
    rw [hz, sub_self, zero_smul, smul_zero]
  · rw [smul_zero, smul_zero]

/-- The form X^(-z) dX/X, with positive and negative powers in the localization. -/
def resonantForm (z : ℤ) : Ω[S₀⁄ℚ] :=
  (x₀ ^ (-z).toNat * u₀ ^ z.toNat) • (u₀ • KaehlerDifferential.D ℚ S₀ x₀)

theorem resonantCoeff_form (z : ℤ) : resonantCoeff z (logCoeff (resonantForm z)) = 1 := by
  change resonantCoeff z (x₀ * kaehlerEquiv ℚ (resonantForm z)) = 1
  rw [resonantForm, map_smul, map_smul, kaehlerEquiv_D, derivAwayX_apply_X,
    smul_eq_mul, smul_eq_mul, mul_one, mul_left_comm, IsLocalization.Away.mul_invSelf,
    mul_one, resonantCoeff_monomial, if_pos (by omega)]

/-- The resonant form is nonzero and cannot have a Laurent primitive. -/
theorem resonantForm_obstruction (z : ℤ) :
    resonantForm z ≠ 0 ∧ resonantForm z ∉ LinearMap.range (residueConnection (z : ℚ)) := by
  have h := resonantCoeff_form z
  constructor
  · intro he
    rw [he, map_zero, map_zero] at h
    exact zero_ne_one h
  · rintro ⟨s, hs⟩
    rw [← hs, resonantCoeff_image] at h
    exact zero_ne_one h

end

end GLC1.Torus.PuncturedLine
