import GLC1TorusHorizontal

/-!
# Horizontal coadjoint coordinates on the punctured affine line

Work in the actual localization of k[X] away from X, with the derivation
from GLCAffineOperator. For a horizontal fraction p/X^n, the numerator
satisfies X p' = n p. In characteristic zero only degree n can survive.
-/

set_option warningAsError true

open Polynomial GLCAffineOperator

namespace GLC1.Torus.PuncturedLine

noncomputable section

variable {k : Type*} [Field k]

/-- The polynomial ring embeds in its localization at powers of X. -/
theorem polynomial_injective : Function.Injective (algebraMap k[X] (AwayX k)) :=
  IsLocalization.injective (AwayX k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero (R := k)))

/-- Clearing the denominator of a horizontal section gives an equation
in the polynomial ring, including when the denominator is 1. -/
theorem numerator_eq (s : AwayX k) (hs : derivAwayX k s = 0) (n : ℕ) (p : k[X])
    (hp : s * algebraMap k[X] (AwayX k) X ^ n = algebraMap k[X] (AwayX k) p) :
    X * derivative p = p * (n : k[X]) := by
  let x := algebraMap k[X] (AwayX k) X
  have hx : derivAwayX k x = 1 := derivAwayX_apply_X k
  have hpow : x * derivAwayX k (x ^ n) = x ^ n * (n : AwayX k) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Derivation.leibniz_pow, hx, Nat.succ_sub_one, smul_eq_mul, mul_one,
        nsmul_eq_mul, pow_succ', mul_left_comm, mul_comm (↑(m + 1) : AwayX k)]
  apply polynomial_injective
  rw [map_mul, map_mul, map_natCast, ← derivAwayX_apply_polynomial, ← hp]
  change x * derivAwayX k (s * x ^ n) = s * x ^ n * (n : AwayX k)
  rw [Derivation.leibniz, hs, smul_zero, add_zero, smul_eq_mul, mul_left_comm,
    hpow, mul_assoc]

/-- A nonzero point makes every allowed denominator invertible. -/
def evalAt (x : k) (hx : x ≠ 0) : AwayX k →ₐ[k] k :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (X : k[X])) (f := aeval x) (by
    rintro ⟨p, n, rfl⟩
    change IsUnit (aeval x (X ^ n))
    rw [map_pow, aeval_X]
    exact (IsUnit.mk0 x hx).pow n)

theorem evalAt_polynomial (x : k) (hx : x ≠ 0) (p : k[X]) :
    evalAt x hx (algebraMap k[X] (AwayX k) p) = aeval x p := by
  rw [evalAt, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem evalAt_invX (x : k) (hx : x ≠ 0) :
    evalAt x hx (IsLocalization.Away.invSelf (S := AwayX k) (X : k[X])) = x⁻¹ := by
  have h := congrArg (evalAt x hx) (IsLocalization.Away.mul_invSelf (S := AwayX k) (X : k[X]))
  rw [map_mul, evalAt_polynomial, aeval_X, map_one] at h
  exact mul_left_cancel₀ hx (h.trans (mul_inv_cancel₀ hx).symm)

/-- The free coadjoint coordinates differentiated along the localized vector field. -/
def coordinateDerivative (k : Type*) [Field k] (ι : Type*) :
    (ι → AwayX k) →ₗ[k] (ι → AwayX k) :=
  (derivAwayX k).toLinearMap.compLeft ι

variable [CharZero k]

/-- Compare coefficients in the Euler equation, including the constant term. -/
theorem eq_monomial (p : k[X]) (n : ℕ) (h : X * derivative p = p * (n : k[X])) :
    p = C (p.coeff n) * X ^ n := by
  ext i
  rw [coeff_C_mul_X_pow]
  split_ifs with hi
  · rw [hi]
  have he : p.coeff i * (i : k) = p.coeff i * (n : k) := by
    have hc := congrArg (fun q : k[X] => q.coeff i) h
    change (X * derivative p).coeff i = (p * (n : k[X])).coeff i at hc
    rw [← map_natCast (C : k →+* k[X]) n, coeff_mul_C] at hc
    cases i with
    | zero => simpa only [coeff_X_mul_zero, Nat.cast_zero, mul_zero] using hc
    | succ j => simpa only [coeff_X_mul, coeff_derivative, Nat.cast_succ] using hc
  by_contra hne
  exact hi (Nat.cast_injective (mul_left_cancel₀ hne he))

/-- The kernel of the localized derivation on all of k[X, X⁻¹]. -/
theorem deriv_eq_zero_iff (s : AwayX k) :
    derivAwayX k s = 0 ↔ ∃ c : k, s = algebraMap k (AwayX k) c := by
  constructor
  · intro hs
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (X : k[X]) s
    have h := eq_monomial p n (numerator_eq s hs n p hp)
    refine ⟨p.coeff n, ?_⟩
    apply ((IsLocalization.Away.algebraMap_isUnit (S := AwayX k) (X : k[X])).pow n).mul_left_inj.mp
    rw [hp, IsScalarTower.algebraMap_apply k k[X] (AwayX k)]
    exact (congrArg (algebraMap k[X] (AwayX k)) h).trans (by rw [map_mul, map_pow]; rfl)
  · rintro ⟨c, rfl⟩
    exact (derivAwayX k).map_algebraMap c

variable {ι : Type*}

theorem horizontal_iff_constant (s : ι → AwayX k) :
    coordinateDerivative k ι s = 0 ↔ ∃ c : ι → k, s = fun i => algebraMap k (AwayX k) (c i) := by
  constructor
  · intro hs
    have h (i : ι) := (deriv_eq_zero_iff (s i)).mp (congrFun hs i)
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩
  · rintro ⟨c, rfl⟩
    exact funext fun i => (derivAwayX k).map_algebraMap (c i)

/-- At every nonzero rational point, evaluation identifies the horizontal
sections on D(X) with the fiber. The inverse is constant extension. -/
def horizontalEval (ι : Type*) (x : k) (hx : x ≠ 0) :
    LinearMap.ker (coordinateDerivative k ι) ≃ₗ[k] (ι → k) where
  toFun s i := evalAt x hx (s.val i)
  invFun c := ⟨fun i => algebraMap k (AwayX k) (c i),
    funext fun i => (derivAwayX k).map_algebraMap (c i)⟩
  map_add' s t := by funext i; exact map_add (evalAt x hx) (s.val i) (t.val i)
  map_smul' r s := by funext i; exact map_smul (evalAt x hx) r (s.val i)
  left_inv s := by
    apply Subtype.ext
    obtain ⟨c, hc⟩ := (horizontal_iff_constant s.val).mp s.property
    funext i
    change algebraMap k (AwayX k) (evalAt x hx (s.val i)) = s.val i
    rw [hc, AlgHom.commutes]
    rfl
  right_inv c := by funext i; exact (evalAt x hx).commutes (c i)

theorem eval_zero_iff (x : k) (hx : x ≠ 0) (s : ι → AwayX k)
    (hs : coordinateDerivative k ι s = 0) :
    (fun i => evalAt x hx (s i)) = 0 ↔ s = 0 := by
  rw [show (fun i => evalAt x hx (s i)) = horizontalEval ι x hx ⟨s, hs⟩ from rfl,
    LinearEquiv.map_eq_zero_iff]
  exact Subtype.ext_iff

/-- The torus zero-fiber test at one point of D(X) detects a horizontal covector. -/
theorem chevalley_at_iff [Fintype ι] [DecidableEq ι] (x : k) (hx : x ≠ 0)
    (A : (ι → AwayX k) →ₗ[AwayX k] AwayX k)
    (hA : coordinateDerivative k ι (fun i => A (Pi.single i 1)) = 0) :
    InChevalleyZeroFiber k (baseChangeCovector (evalAt x hx) A) ↔ A = 0 := by
  refine (chevalley_eq_zero_iff k _).trans ?_
  rw [← (LinearEquiv.piRing k k ι k).map_eq_zero_iff,
    ← (LinearEquiv.piRing (AwayX k) (AwayX k) ι (AwayX k)).map_eq_zero_iff]
  change (fun i => baseChangeCovector (evalAt x hx) A (Pi.single i 1)) = 0 ↔ _
  simp only [baseChangeCovector_single]
  exact eval_zero_iff x hx _ hA

end

end GLC1.Torus.PuncturedLine
