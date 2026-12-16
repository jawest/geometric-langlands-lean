import GLCPolynomialOperators
import GLCAffineOperator
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Restriction to the Laurent overlap

The coordinate derivation is extended along k[X] → k[X,X⁻¹].
Order is defined by commutators with all Laurent multipliers.
-/

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

open LaurentPolynomial (T)
open GLCPolynomialWeyl (Weyl X D)
variable (k : Type u) [CommRing k]
local notation "L" => LaurentPolynomial k

abbrev Op := Module.End k L

local instance tower : IsScalarTower k (Polynomial k) L :=
  IsScalarTower.of_algebraMap_eq fun r => by
    rw [LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.algebraMap_eq,
      Polynomial.toLaurent_C, LaurentPolynomial.C_eq_algebraMap]

def deriv : Derivation k L L :=
  GLCAffineOperator.extendDerivation (Submonoid.powers (Polynomial.X : Polynomial k))
    (Polynomial.mkDerivation k (1 : L))

theorem deriv_polynomial (p : Polynomial k) :
    deriv k p.toLaurent = p.derivative.toLaurent := by
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent, ← LaurentPolynomial.algebraMap_eq_toLaurent]
  rw [deriv, GLCAffineOperator.extendDerivation_algebraMap, Polynomial.mkDerivation_apply,
    Algebra.smul_def, mul_one]

theorem deriv_X : deriv k (T 1) = 1 := by
  rw [← Polynomial.toLaurent_X, deriv_polynomial, Polynomial.derivative_X, map_one]

theorem deriv_inv : deriv k (T (-1)) = -T (-2) := by
  have h : (T 1 : L) * T (-1) = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  have e := congrArg (deriv k) h
  rw [Derivation.leibniz, deriv_X, smul_eq_mul, smul_eq_mul, mul_one,
    Derivation.map_one_eq_zero] at e
  have a := congrArg (fun z : L => T (-1) * z) (eq_neg_of_add_eq_zero_left e)
  dsimp only at a
  rw [← mul_assoc, mul_comm (T (-1)), h, one_mul, mul_neg, ← LaurentPolynomial.T_add] at a
  exact a

def mult : L →ₐ[k] Op k := Algebra.lsmul k k L

theorem mult_apply (p q : L) : mult k p q = p * q := rfl

def comm (p : L) : Op k →ₗ[k] Op k :=
  LinearMap.mulRight k (mult k p) - LinearMap.mulLeft k (mult k p)

theorem comm_apply (p : L) (F : Op k) :
    comm k p F = F * mult k p - mult k p * F := rfl

theorem comm_deriv (p : L) :
    comm k p (deriv k).toLinearMap = mult k (deriv k p) := by
  apply LinearMap.ext
  intro q
  simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply,
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  rw [add_sub_cancel_left, mul_comm]

theorem comm_inv :
    comm k (T (-1)) (deriv k).toLinearMap = -mult k (T (-2)) := by
  rw [comm_deriv, deriv_inv, map_neg]

theorem comm_X : comm k (T 1) (deriv k).toLinearMap = 1 := by
  rw [comm_deriv, deriv_X, map_one]

def action : Weyl k →ₐ[k] Op k :=
  GLCPolynomialWeyl.lift k (mult k (T 1)) (deriv k).toLinearMap (comm_X k)

theorem action_X : action k (X k) = mult k (T 1) := GLCPolynomialWeyl.lift_X k _ _ _
theorem action_D : action k (D k) = (deriv k).toLinearMap := GLCPolynomialWeyl.lift_D k _ _ _

theorem action_polynomial (a : Weyl k) (p : Polynomial k) :
    action k a p.toLaurent = (GLCPolynomialWeyl.ordinary k a p).toLaurent := by
  induction a using GLCPolynomialWeyl.induction generalizing p with
  | scalar c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    change c • p.toLaurent = (c • p).toLaurent
    exact (map_smul Polynomial.toLaurentAlg c p).symm
  | coord =>
    rw [action_X, GLCPolynomialWeyl.ordinary_X, mult_apply, GLCPolynomialWeyl.mult_apply,
      map_mul, Polynomial.toLaurent_X]
  | diff =>
    rw [action_D, GLCPolynomialWeyl.ordinary_D]
    exact deriv_polynomial k p
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, ha]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, map_add]

/-- Commuting with X forces multiplication, including on negative powers. -/
theorem centralizer (F : Op k) (h : comm k (T 1) F = 0) : F = mult k (F 1) := by
  have e := sub_eq_zero.mp ((comm_apply k _ _).symm.trans h)
  have hx (q : L) : F (T 1 * q) = T 1 * F q := LinearMap.congr_fun e q
  refine LinearMap.ext fun p => ?_
  rw [mult_apply]
  induction p using LaurentPolynomial.reduce_to_polynomial_of_mul_T with
  | Qf p =>
    induction p using Polynomial.induction_on with
    | C c =>
      rw [Polynomial.toLaurent_C, ← mul_one (LaurentPolynomial.C c),
        ← LaurentPolynomial.smul_eq_C_mul, map_smul, mul_comm (F 1),
        LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.smul_eq_C_mul, mul_one]
    | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add]
    | monomial n c ih =>
      rw [map_mul, map_pow, Polynomial.toLaurent_X] at ih ⊢
      rw [pow_succ', mul_left_comm, hx, ih, mul_left_comm]
  | QT p ih =>
    rw [mul_comm p, hx, mul_left_comm] at ih
    exact (LaurentPolynomial.isUnit_T 1).mul_right_inj.mp ih

theorem commute_comm (p q : L) (F : Op k) :
    comm k p (comm k q F) = comm k q (comm k p F) := by
  have e : mult k p * mult k q = mult k q * mult k p := by
    rw [← map_mul, ← map_mul, mul_comm]
  simp only [comm_apply, sub_mul, mul_sub, ← mul_assoc]
  rw [e, mul_assoc F (mult k p), mul_assoc F (mult k q), e]
  abel

theorem comm_mul (p : L) (S T : Op k) :
    comm k p (S * T) = comm k p S * T + S * comm k p T := by
  simp only [comm_apply, sub_mul, mul_sub, mul_assoc]
  abel

private def nextOrder (V : Submodule k (Op k)) : Submodule k (Op k) :=
  ⨅ p : L, V.comap (comm k p)

def orderLe : ℕ → Submodule k (Op k)
  | 0 => nextOrder k ⊥
  | n + 1 => nextOrder k (orderLe n)

theorem order_zero (T : Op k) :
    T ∈ orderLe k 0 ↔ ∀ p, comm k p T = 0 := by
  simp only [orderLe, nextOrder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_bot]

theorem order_succ (n : ℕ) (T : Op k) :
    T ∈ orderLe k (n + 1) ↔ ∀ p, comm k p T ∈ orderLe k n := by
  simp only [orderLe, nextOrder, Submodule.mem_iInf, Submodule.mem_comap]

theorem order_mono : Monotone (orderLe k) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro T h
    apply (order_succ k 0 T).mpr
    intro p
    rw [(order_zero k T).mp h p]
    exact (orderLe k 0).zero_mem
  | succ n ih =>
    intro T h
    exact (order_succ k _ _).mpr fun p => ih ((order_succ k _ _).mp h p)

theorem order_zero_iff_X (F : Op k) :
    F ∈ orderLe k 0 ↔ comm k (T 1) F = 0 := by
  refine ⟨fun h => (order_zero k _).mp h _, fun h => ?_⟩
  rw [centralizer k F h]
  apply (order_zero k _).mpr
  intro p
  rw [comm_apply, ← map_mul, ← map_mul, mul_comm p, sub_self]

/-- The single-coordinate test follows recursively from commuting brackets. -/
theorem order_succ_iff_X (n : ℕ) (F : Op k) :
    F ∈ orderLe k (n+1) ↔ comm k (T 1) F ∈ orderLe k n := by
  refine ⟨fun h => (order_succ k n _).mp h _, ?_⟩
  induction n generalizing F with
  | zero =>
    intro h
    apply (order_succ k _ _).mpr
    intro p
    rw [order_zero_iff_X, commute_comm]
    exact (order_zero k _).mp h _
  | succ n ih =>
    intro h
    apply (order_succ k _ _).mpr
    intro p
    apply ih
    rw [commute_comm]
    exact (order_succ k _ _).mp h _

theorem mult_order_zero (p : L) : mult k p ∈ orderLe k 0 := by
  apply (order_zero k _).mpr
  intro q
  rw [comm_apply, ← map_mul, ← map_mul, mul_comm p q, sub_self]

theorem order_mul {i j : ℕ} {S T : Op k}
    (hs : S ∈ orderLe k i) (ht : T ∈ orderLe k j) : S * T ∈ orderLe k (i + j) := by
  induction i generalizing j S T with
  | zero =>
    rw [zero_add]
    induction j generalizing T with
    | zero =>
      apply (order_zero k _).mpr
      intro p
      rw [comm_mul, (order_zero k _).mp hs, (order_zero k _).mp ht, mul_zero, zero_mul, add_zero]
    | succ j ih =>
      apply (order_succ k _ _).mpr
      intro p
      rw [comm_mul, (order_zero k _).mp hs, zero_mul, zero_add]
      exact ih ((order_succ k _ _).mp ht p)
  | succ i ih =>
    induction j generalizing T with
    | zero =>
      rw [Nat.add_zero]
      apply (order_succ k _ _).mpr
      intro p
      rw [comm_mul, (order_zero k _).mp ht, mul_zero, add_zero]
      exact ih ((order_succ k _ _).mp hs p) ht
    | succ j hj =>
      rw [Nat.add_succ]
      apply (order_succ k _ _).mpr
      intro p
      rw [comm_mul]
      refine (orderLe k _).add_mem ?_ (hj ((order_succ k _ _).mp ht p))
      rw [Nat.succ_add, ← Nat.add_succ]
      exact ih ((order_succ k _ _).mp hs p) ht

/-- Actual finite-order k-linear differential operators on the Laurent ring. -/
def finiteOrder : Subalgebra k (Op k) where
  carrier := {T | ∃ n, T ∈ orderLe k n}
  algebraMap_mem' c := ⟨0, by
    rw [← (mult k).commutes c]
    exact mult_order_zero k _⟩
  add_mem' := by
    rintro S T ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, (orderLe k _).add_mem (order_mono k (le_max_left i j) hi)
      (order_mono k (le_max_right i j) hj)⟩
  mul_mem' := by
    rintro S T ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, order_mul k hi hj⟩

theorem order_deriv : (deriv k).toLinearMap ∈ orderLe k 1 := by
  apply (order_succ k 0 _).mpr
  intro p
  rw [comm_deriv]
  exact mult_order_zero k _

theorem action_finite (a : Weyl k) : action k a ∈ finiteOrder k := by
  induction a using GLCPolynomialWeyl.induction with
  | scalar c => rw [AlgHom.commutes]; exact (finiteOrder k).algebraMap_mem c
  | coord => rw [action_X]; exact ⟨0, mult_order_zero k _⟩
  | diff => rw [action_D]; exact ⟨1, order_deriv k⟩
  | mul a b ha hb => rw [map_mul]; exact (finiteOrder k).mul_mem ha hb
  | add a b ha hb => rw [map_add]; exact (finiteOrder k).add_mem ha hb

theorem action_lower (a : Weyl k) :
    action k (GLCPolynomialWeyl.lower k a) = comm k (T 1) (action k a) := by
  change action k (a * X k - X k * a) = _
  rw [map_sub, map_mul, map_mul, action_X, comm_apply]

end
end GLCLaurent
