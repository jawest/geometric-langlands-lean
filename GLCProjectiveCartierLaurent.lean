import GLCProjectiveLineLogClass
import Mathlib.Algebra.Polynomial.Expand

/-! In the overlap frame dX/X, the Kähler differential acts by the
integer exponent. The power map acts on exponents alone. -/

open Polynomial KaehlerDifferential
open LaurentPolynomial (T invert)
namespace GLC1.ProjectiveLine.Cartier
noncomputable section
universe u
open TwoChart Forms DeRham Cech Sections
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k]
local notation "L₀" => LaurentPolynomial k

/-- Convert dX coordinates to dX/X coordinates. -/
def logFrame : L₀ ≃ₗ[k] L₀ where
  toFun f := f * T 1
  invFun f := f * T (-1)
  left_inv f := by
    dsimp
    rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
  right_inv f := by
    dsimp
    rw [LaurentPolynomial.mul_T_assoc, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]
  map_add' _ _ := add_mul _ _ _
  map_smul' _ _ := smul_mul_assoc _ _ _

def euler : L₀ →ₗ[k] L₀ :=
  (logFrame k).toLinearMap.comp (((laurentFrame k).restrictScalars k).toLinearMap.comp
    (D k L₀).toLinearMap)

theorem euler_T (m : ℤ) : euler k (T m) = (m : k) • T m := by
  have h := congrArg (overlapCoordinate k) (LogClass.representative_eq k m)
  change overlapCoordinate k ((overlapCoordinate k).symm
    (laurentFrame k (LogClass.entry k (-m) 1 • D k L₀ (LogClass.entry k m 1)))) =
    overlapCoordinate k ((m : k) • (overlapCoordinate k).symm (T (-1))) at h
  rw [LinearEquiv.apply_symm_apply, map_smul (overlapCoordinate k), LinearEquiv.apply_symm_apply,
    LogClass.entry_one, LogClass.entry_one, map_smul, smul_eq_mul] at h
  change laurentFrame k (D k L₀ (T m)) * T 1 = _
  apply (LaurentPolynomial.isUnit_T (-m)).mul_right_inj.mp
  rw [← mul_assoc, h, smul_mul_assoc, mul_smul_comm, ← LaurentPolynomial.T_add,
    ← LaurentPolynomial.T_add, neg_add_cancel, neg_add_cancel]

theorem euler_coeff (f : L₀) (m : ℤ) : euler k f m = f m * (m : k) := by
  induction f using LaurentPolynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb, add_mul]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, euler_T]
    change a * ((n : k) * (Finsupp.single n (1 : k) : ℤ →₀ k) m) =
      a * (Finsupp.single n (1 : k) : ℤ →₀ k) m * (m : k)
    by_cases h : n = m <;> simp [Finsupp.single_apply, h]

variable (p : ℕ)
def stretch : L₀ →ₐ[k] L₀ :=
  AddMonoidAlgebra.mapDomainAlgHom k k (AddMonoidHom.mulLeft (p : ℤ))

theorem stretch_T (m : ℤ) : stretch k p (T m) = T (p * m) :=
  Finsupp.mapDomain_single

theorem stretch_chart (f : k[X]) :
    stretch k p f.toLaurent = (expand k p f).toLaurent := by
  have h : (stretch k p).comp toLaurentAlg = toLaurentAlg.comp (expand k p) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, toLaurentAlg_apply, toLaurent_X, stretch_T, expand_X,
      toLaurent_X_pow, mul_one]
  exact DFunLike.congr_fun h f

variable [NeZero p]
private theorem inj : Function.Injective (fun m : ℤ => (p : ℤ) * m) :=
  mul_right_injective₀ (by exact_mod_cast NeZero.ne p)

def selectP : L₀ →ₗ[k] L₀ where
  toFun f := Finsupp.comapDomain _ f (inj p).injOn
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem selectP_coeff (f : L₀) (m : ℤ) : selectP k p f m = f (p * m) := rfl

theorem select_stretch (f : L₀) : selectP k p (stretch k p f) = f := by
  apply LaurentPolynomial.ext
  intro m
  exact Finsupp.mapDomain_apply (inj p) f m

omit [NeZero p] in
theorem stretch_miss (f : L₀) {m : ℤ} (h : ¬(p : ℤ) ∣ m) : stretch k p f m = 0 :=
  Finsupp.mapDomain_notin_range (f := fun n : ℤ => (p : ℤ) * n) f m
    (fun ⟨n, he⟩ => h ⟨n, he.symm⟩)

end
end GLC1.ProjectiveLine.Cartier
