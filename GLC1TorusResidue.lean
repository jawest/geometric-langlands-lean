import GLC1TorusLogarithmic

/-!
# Scalar residues on the punctured affine line

For ∇ = d + r dX/X on k[X, X⁻¹], every Laurent exponent m of a
horizontal section must satisfy m + r = 0 in k. We read the coefficients
in any expression p/X^n for the given element of the localization.
-/

set_option warningAsError true

open GLCAffineOperator Polynomial KaehlerDifferential

namespace GLC1.Torus.PuncturedLine

noncomputable section

variable {k : Type*} [Field k]

local notation "x₀" => algebraMap k[X] (AwayX k) (X : k[X])
local notation "u₀" => IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])

/-- Rank one with connection form r dX/X in the given frame. -/
def residueConnection (r : k) : AwayX k →ₗ[k] Ω[AwayX k⁄k] :=
  (D k (AwayX k)).toLinearMap + (LinearMap.toSpanSingleton (AwayX k) _
    ((algebraMap k (AwayX k) r * u₀) • D k (AwayX k) x₀)).restrictScalars k

theorem residueConnection_apply (r : k) (s : AwayX k) :
    residueConnection r s = D k (AwayX k) s +
      s • ((algebraMap k (AwayX k) r * u₀) • D k (AwayX k) x₀) := rfl

theorem residueConnection_leibniz (r : k) (f s : AwayX k) :
    residueConnection r (f * s) = f • residueConnection r s + s • D k (AwayX k) f := by
  rw [residueConnection_apply, residueConnection_apply, Derivation.leibniz, smul_add,
    ← smul_smul, add_right_comm]

variable (k) in
theorem residueConnection_one : residueConnection (1 : k) = logConnection k := by
  apply LinearMap.ext
  intro s
  rw [residueConnection_apply, map_one, one_mul, logConnection_apply]

/-- Contract with the localized coordinate derivation and multiply by the unit X. -/
theorem residue_zero_iff_euler (r : k) (s : AwayX k) :
    residueConnection r s = 0 ↔
      x₀ * derivAwayX k s + s * algebraMap k (AwayX k) r = 0 := by
  have hx := IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])
  rw [← (kaehlerEquiv k).map_eq_zero_iff, ← hx.mul_right_inj, mul_zero,
    residueConnection_apply, map_add, kaehlerEquiv_D, map_smul, map_smul,
    kaehlerEquiv_D, derivAwayX_apply_X, smul_eq_mul, smul_eq_mul, mul_one, mul_add,
    mul_left_comm x₀ s, mul_left_comm x₀, IsLocalization.Away.mul_invSelf, mul_one]

/-- The Euler equation after clearing the denominator. -/
theorem residue_zero_iff_numerator (r : k) (s : AwayX k) (n : ℕ) (p : k[X])
    (hp : s * x₀ ^ n = algebraMap k[X] (AwayX k) p) :
    residueConnection r s = 0 ↔ X * derivative p + p * C r = p * C (n : k) := by
  have hx := IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])
  have hpow := congrArg (algebraMap k[X] (AwayX k))
    (numerator_eq 1 (derivAwayX k).map_one_eq_zero n (X ^ n) (by rw [one_mul, map_pow]))
  rw [map_mul, map_mul, map_natCast, ← derivAwayX_apply_polynomial, map_pow] at hpow
  have hprod : x₀ * derivAwayX k (s * x₀ ^ n) =
      s * x₀ ^ n * (n : AwayX k) + x₀ ^ n * (x₀ * derivAwayX k s) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, mul_left_comm x₀ s,
      hpow, mul_assoc s, mul_left_comm x₀ (x₀ ^ n)]
  have hC (a : k) : algebraMap k[X] (AwayX k) (C a) = algebraMap k (AwayX k) a :=
    (IsScalarTower.algebraMap_apply k k[X] (AwayX k) a).symm
  rw [residue_zero_iff_euler, ← polynomial_injective.eq_iff, map_add, map_mul, map_mul,
    map_mul, ← derivAwayX_apply_polynomial, ← hp, hC, hC, map_natCast, hprod,
    add_assoc, add_eq_left, mul_comm s (x₀ ^ n), mul_assoc (x₀ ^ n) s, ← mul_add]
  simpa only [mul_zero] using ((hx.pow n).mul_right_inj
    (b := x₀ * derivAwayX k s + s * algebraMap k (AwayX k) r) (c := 0)).symm

/-- For any representative p/X^n, its i-th numerator coefficient is the
Laurent coefficient at exponent i − n. It can survive precisely at −r. -/
theorem residue_zero_iff_coeff (r : k) (s : AwayX k) (n : ℕ) (p : k[X])
    (hp : s * x₀ ^ n = algebraMap k[X] (AwayX k) p) :
    residueConnection r s = 0 ↔ ∀ i : ℕ, p.coeff i ≠ 0 → (i : k) + r = (n : k) := by
  rw [residue_zero_iff_numerator r s n p hp, Polynomial.ext_iff]
  apply forall_congr'
  intro i
  have h : (X * derivative p).coeff i = p.coeff i * (i : k) := by
    cases i with
    | zero => simp
    | succ j => simp only [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  rw [coeff_add, h, coeff_mul_C, coeff_mul_C, ← mul_add]
  constructor
  · exact fun he hi => mul_left_cancel₀ hi he
  · intro he
    by_cases hi : p.coeff i = 0
    · rw [hi, zero_mul, zero_mul]
    · rw [he hi]

/-- No nonzero horizontal Laurent section exists if the residue lies
outside the image of the integers in the base field. -/
theorem ker_residue_of_nonintegral (r : k) (hr : ∀ z : ℤ, (z : k) ≠ r) :
    LinearMap.ker (residueConnection r) = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro s hs
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (X : k[X]) s
  have h := (residue_zero_iff_coeff r s n p hp).mp hs
  have hzero : p = 0 := by
    ext i
    rw [coeff_zero]
    by_contra hi
    apply hr ((n : ℤ) - i)
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ← h i hi, add_sub_cancel_left]
  apply ((IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])).pow n).mul_left_inj.mp
  rw [hp, hzero, map_zero, zero_mul]

/-- A Laurent monomial of exponent i − n is horizontal at residue n − i. -/
theorem residue_monomial_iff (r : k) (i n : ℕ) :
    residueConnection r (x₀ ^ i * u₀ ^ n) = 0 ↔ (i : k) + r = (n : k) := by
  have hp : x₀ ^ i * u₀ ^ n * x₀ ^ n = algebraMap k[X] (AwayX k) (X ^ i) := by
    rw [mul_assoc, ← mul_pow, mul_comm u₀, IsLocalization.Away.mul_invSelf,
      one_pow, mul_one, map_pow]
  rw [residue_zero_iff_coeff _ _ _ _ hp]
  constructor
  · exact fun h => h i (by simp)
  · intro h j hj
    have he : i = j := by
      by_contra hne
      exact hj (by simp [coeff_X_pow, hne, Ne.symm hne])
    exact he ▸ h

/-- Conversely, any integral residue admits a nonzero horizontal monomial. -/
theorem ker_residue_eq_bot_iff (r : k) :
    LinearMap.ker (residueConnection r) = ⊥ ↔ ∀ z : ℤ, (z : k) ≠ r := by
  refine ⟨?_, ker_residue_of_nonintegral r⟩
  rintro h z rfl
  have hz : ((-z).toNat : ℤ) + z = (z.toNat : ℤ) := by omega
  have hz' : ((-z).toNat : k) + (z : k) = (z.toNat : k) := by
    simpa only [Int.cast_add, Int.cast_natCast] using congrArg (fun y : ℤ => (y : k)) hz
  have hm := LinearMap.ker_eq_bot'.mp h _ ((residue_monomial_iff _ _ _).mpr hz')
  have he := congrArg (evalAt (1 : k) one_ne_zero) hm
  simp [evalAt_polynomial, evalAt_invX] at he

/-- The half-residue connection over ℚ has no nonzero horizontal section. -/
theorem ker_residue_half : LinearMap.ker (residueConnection (1 / 2 : ℚ)) = ⊥ := by
  apply ker_residue_of_nonintegral
  intro z hz
  have hq : (z : ℚ) * 2 = 1 := (eq_div_iff (by norm_num : (2 : ℚ) ≠ 0)).mp hz
  have hi : z * 2 = 1 := by exact_mod_cast hq
  omega

end

end GLC1.Torus.PuncturedLine
