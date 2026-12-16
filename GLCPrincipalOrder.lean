import GLCAffineOperator
import GLCPolynomialOperators

/-!
# Commutator order on a principal localization of k[X]

Use any model of the localization. This includes the iterated localization
at the image of a second polynomial. We use the commutator with every
multiplier for the order bound, including multipliers with denominators.
-/

namespace GLCPrincipal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]

abbrev Op := Module.End k R

def mult : R →ₐ[k] Op k R := Algebra.lsmul k k R

theorem mult_apply (p q : R) : mult k R p q = p * q := rfl

def comm (p : R) : Op k R →ₗ[k] Op k R :=
  LinearMap.mulRight k (mult k R p) - LinearMap.mulLeft k (mult k R p)

theorem comm_apply (p : R) (F : Op k R) :
    comm k R p F = F * mult k R p - mult k R p * F := rfl

theorem comm_mul (p : R) (S T : Op k R) :
    comm k R p (S * T) = comm k R p S * T + S * comm k R p T := by
  simp only [comm_apply, sub_mul, mul_sub, mul_assoc]
  abel

private def nextOrder (V : Submodule k (Op k R)) : Submodule k (Op k R) :=
  ⨅ p : R, V.comap (comm k R p)

def orderLe : ℕ → Submodule k (Op k R)
  | 0 => nextOrder k R ⊥
  | n + 1 => nextOrder k R (orderLe n)

theorem order_zero (T : Op k R) :
    T ∈ orderLe k R 0 ↔ ∀ p, comm k R p T = 0 := by
  simp only [orderLe, nextOrder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_bot]

theorem order_succ (n : ℕ) (T : Op k R) :
    T ∈ orderLe k R (n + 1) ↔ ∀ p, comm k R p T ∈ orderLe k R n := by
  simp only [orderLe, nextOrder, Submodule.mem_iInf, Submodule.mem_comap]

theorem order_mono : Monotone (orderLe k R) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero =>
    intro T h
    apply (order_succ k R 0 T).mpr
    intro p
    rw [(order_zero k R T).mp h p]
    exact (orderLe k R 0).zero_mem
  | succ n ih =>
    intro T h
    exact (order_succ k R _ _).mpr fun p => ih ((order_succ k R _ _).mp h p)

theorem mult_order_zero (p : R) : mult k R p ∈ orderLe k R 0 := by
  apply (order_zero k R _).mpr
  intro q
  rw [comm_apply, ← map_mul, ← map_mul, mul_comm p q, sub_self]

theorem order_mul {i j : ℕ} {S T : Op k R}
    (hs : S ∈ orderLe k R i) (ht : T ∈ orderLe k R j) : S * T ∈ orderLe k R (i + j) := by
  induction i generalizing j S T with
  | zero =>
    rw [zero_add]
    induction j generalizing T with
    | zero =>
      apply (order_zero k R _).mpr
      intro p
      rw [comm_mul, (order_zero k R _).mp hs, (order_zero k R _).mp ht, mul_zero, zero_mul, add_zero]
    | succ j ih =>
      apply (order_succ k R _ _).mpr
      intro p
      rw [comm_mul, (order_zero k R _).mp hs, zero_mul, zero_add]
      exact ih ((order_succ k R _ _).mp ht p)
  | succ i ih =>
    induction j generalizing T with
    | zero =>
      rw [Nat.add_zero]
      apply (order_succ k R _ _).mpr
      intro p
      rw [comm_mul, (order_zero k R _).mp ht, mul_zero, add_zero]
      exact ih ((order_succ k R _ _).mp hs p) ht
    | succ j hj =>
      rw [Nat.add_succ]
      apply (order_succ k R _ _).mpr
      intro p
      rw [comm_mul]
      refine (orderLe k R _).add_mem ?_ (hj ((order_succ k R _ _).mp ht p))
      rw [Nat.succ_add, ← Nat.add_succ]
      exact ih ((order_succ k R _ _).mp hs p) ht

/-- Actual finite-order k-linear differential operators on the coefficient algebra. -/
def finiteOrder : Subalgebra k (Op k R) where
  carrier := {T | ∃ n, T ∈ orderLe k R n}
  algebraMap_mem' c := ⟨0, by
    rw [← (mult k R).commutes c]
    exact mult_order_zero k R _⟩
  add_mem' := by
    rintro S T ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨max i j, (orderLe k R _).add_mem (order_mono k R (le_max_left i j) hi)
      (order_mono k R (le_max_right i j) hj)⟩
  mul_mem' := by
    rintro S T ⟨i, hi⟩ ⟨j, hj⟩
    exact ⟨i + j, order_mul k R hi hj⟩

variable [Algebra (Polynomial k) R] [IsScalarTower k (Polynomial k) R]
variable (g : Polynomial k) [IsLocalization.Away g R]
local notation "ι" => algebraMap (Polynomial k) R

/-- Extend d/dX using the formally étale localization map. -/
def deriv : Derivation k R R :=
  GLCAffineOperator.extendDerivation (Submonoid.powers g) (Polynomial.mkDerivation k (1 : R))

theorem deriv_polynomial (p : Polynomial k) :
    deriv k R g (ι p) = ι p.derivative := by
  rw [deriv, GLCAffineOperator.extendDerivation_algebraMap, Polynomial.mkDerivation_apply,
    Algebra.smul_def, mul_one]

theorem deriv_inv :
    deriv k R g (IsLocalization.Away.invSelf g) =
      -(ι g.derivative * (IsLocalization.Away.invSelf g)^2) := by
  let y : R := IsLocalization.Away.invSelf g
  have hy : ι g * y = 1 := IsLocalization.Away.mul_invSelf g
  have e := congrArg (deriv k R g) hy
  rw [Derivation.leibniz, deriv_polynomial, smul_eq_mul, smul_eq_mul,
    Derivation.map_one_eq_zero] at e
  have h := congrArg (fun z : R => y * z) (eq_neg_of_add_eq_zero_left e)
  dsimp only at h
  rw [← mul_assoc, mul_comm y, hy, one_mul, mul_neg, ← mul_assoc, mul_comm (y * y),
    ← pow_two] at h
  exact h

theorem comm_deriv (p : R) :
    comm k R p (deriv k R g).toLinearMap = mult k R (deriv k R g p) := by
  apply LinearMap.ext
  intro q
  simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply,
    Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  rw [add_sub_cancel_left, mul_comm]

theorem comm_X : comm k R (ι Polynomial.X) (deriv k R g).toLinearMap = 1 := by
  rw [comm_deriv, deriv_polynomial, Polynomial.derivative_X, map_one, map_one]

theorem order_deriv : (deriv k R g).toLinearMap ∈ orderLe k R 1 := by
  apply (order_succ k R 0 _).mpr
  intro p
  rw [comm_deriv]
  exact mult_order_zero k R _

include g in
/-- A map commuting with the coordinate commutes with all polynomial
multipliers. Clearing a denominator then determines it on the localization. -/
theorem centralizer (F : Op k R) (h : comm k R (ι Polynomial.X) F = 0) :
    F = mult k R (F 1) := by
  have e := sub_eq_zero.mp ((comm_apply k R _ _).symm.trans h)
  have hx (z : R) : F (ι Polynomial.X * z) = ι Polynomial.X * F z := LinearMap.congr_fun e z
  have hp (p : Polynomial k) (z : R) : F (ι p * z) = ι p * F z := by
    induction p using Polynomial.induction_on with
    | C c =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k (Polynomial k) R,
        ← Algebra.smul_def, map_smul, Algebra.smul_def]
    | add p q a b => rw [map_add, add_mul, map_add, a, b, add_mul]
    | monomial n c ih =>
      rw [pow_succ', mul_left_comm, map_mul (algebraMap (Polynomial k) R), mul_assoc, hx, ih, mul_assoc]
  refine LinearMap.ext fun z => ?_
  obtain ⟨n,p,hp'⟩ := IsLocalization.Away.surj g z
  apply (IsLocalization.Away.algebraMap_pow_isUnit g n (S := R)).mul_left_inj.mp
  rw [← map_pow, mul_comm (F z), ← hp, mul_comm (ι (g ^ n)), map_pow, hp', mult_apply,
    mul_assoc, hp', mul_comm (F 1)]
  simpa only [mul_one] using hp p 1

omit [IsScalarTower k (Polynomial k) R] in
include g in
/-- Finite operators are determined on the original polynomial algebra. -/
theorem finite_ext (F G : finiteOrder k R) (h : ∀ p, F.val (ι p) = G.val (ι p)) : F = G := by
  have aux (n : ℕ) (A B : Op k R) (ha : A ∈ orderLe k R n) (hb : B ∈ orderLe k R n)
      (he : ∀ p, A (ι p) = B (ι p)) : A = B := by
    induction n generalizing A B with
    | zero =>
      refine LinearMap.ext fun z => ?_
      have u := LinearMap.congr_fun (sub_eq_zero.mp ((comm_apply k R _ _).symm.trans
        ((order_zero k R _).mp ha z))) 1
      have v := LinearMap.congr_fun (sub_eq_zero.mp ((comm_apply k R _ _).symm.trans
        ((order_zero k R _).mp hb z))) 1
      simp only [Module.End.mul_apply, mult_apply, mul_one] at u v
      have h1 := he 1
      rw [map_one] at h1
      rw [u, v, h1]
    | succ n ih =>
      refine LinearMap.ext fun z => ?_
      obtain ⟨m,p,hz⟩ := IsLocalization.Away.surj g z
      have hc : comm k R (ι (g^m)) A = comm k R (ι (g^m)) B := by
        apply ih _ _ ((order_succ k R _ _).mp ha _) ((order_succ k R _ _).mp hb _)
        intro q
        simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply]
        rw [← map_mul, he, he q]
      have e := LinearMap.congr_fun hc z
      simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply] at e
      rw [map_pow, mul_comm (ι g ^ m) z, hz, he p] at e
      exact (IsLocalization.Away.algebraMap_pow_isUnit g m (S := R)).mul_right_inj.mp
        (sub_right_inj.mp e)
  obtain ⟨i,hi⟩ := F.property
  obtain ⟨j,hj⟩ := G.property
  exact Subtype.ext (aux (max i j) _ _ (order_mono k R (le_max_left i j) hi)
    (order_mono k R (le_max_right i j) hj) h)

end
end GLCPrincipal
