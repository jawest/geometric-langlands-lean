import GLCLaurentProductDeRham
import GLCProjectiveLinePower

/-!
# Strict naturality of weight-zero forms for the torus maps

Functions in weight zero are scalars, hence preserved by the algebra maps.
The identities for one-forms hold before taking any quotient. The target
of diagonal pullback in degree two is zero by the one-variable frame.
-/

open KaehlerDifferential
open LaurentPolynomial (T)
open GLC1.ProjectiveLine GLC1.ProjectiveLine.Forms

set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCLaurentProduct
noncomputable section
universe u
variable (k : Type u) [Field k]
local notation "L" => LaurentPolynomial k

theorem diag_mu : (diag k).comp (mu k) = Power.laurent k 2 := by
  apply AddMonoidAlgebra.algHom_ext
  intro n
  change diag k (mu k (T n)) = Power.laurent k 2 (T n)
  rw [mu_T, diag_χ, Power.laurent_T]
  simp [two_mul]

theorem square_log : pullForm k (Power.laurent k 2) (logX k) =
    logX k + logX k := by
  rw [← diag_mu, logX, pullForm_smul, pullForm_D, AlgHom.comp_apply, AlgHom.comp_apply,
    ← pullForm_D, ← pullForm_smul, ← pullForm_D, ← pullForm_smul]
  change pullForm k (diag k) (pullForm k (mu k) (logX k)) = logX k + logX k
  rw [mu_log, map_add, (diag_log k).1, (diag_log k).2]

theorem invariant_pull (a b : k) :
    pullForm k (first k) (a • logX k) = invariant k a 0 ∧
    pullForm k (second k) (b • logX k) = invariant k 0 b ∧
    pullForm k (mu k) (a • logX k) = invariant k a a ∧
    pullForm k (atOne k) (a • logX k) = 0 ∧
    pullForm k (diag k) (invariant k a b) = (a + b) • logX k ∧
    pullForm k (Power.laurent k 2) (a • logX k) = (a + a) • logX k := by
  simp only [invariant, map_add, map_smul, first_log, second_log, mu_log, atOne_log,
    (diag_log k).1, (diag_log k).2, square_log, smul_add, add_smul, zero_smul,
    smul_zero, add_zero, zero_add, and_self]

/-- The exterior square on one variable vanishes. In particular every
alternating pairing applied to the two pulled-back forms vanishes. -/
theorem alternating_zero {M : Type*} [AddCommGroup M] [Module L M]
    (B : Ω[L⁄k] →ₗ[L] Ω[L⁄k] →ₗ[L] M) (h : ∀ ω, B ω ω = 0)
    (ω η : Ω[L⁄k]) : B ω η = 0 := by
  have decomp (x : Ω[L⁄k]) :
      x = laurentFrame k x • (laurentFrame k).symm 1 := by
    apply (laurentFrame k).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  rw [decomp ω, decomp η, map_smul B, LinearMap.smul_apply, map_smul, h, smul_zero, smul_zero]

/-- The diagonal sends the nonconstant character X₁/X₂ to 1.
Taking weight zero need not commute with pullback. -/
theorem diag_collision :
    χ k (1, -1) 0 = 0 ∧ diag k (χ k (1, -1)) = 1 := by
  constructor
  · rw [χ, Finsupp.single_apply, if_neg]
    intro e
    exact one_ne_zero (congrArg Prod.fst e : (1 : ℤ) = 0)
  · rw [diag_χ, add_neg_cancel, LaurentPolynomial.T_zero]

end
end GLCLaurentProduct
