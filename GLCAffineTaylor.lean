import GLCAmitsurConnection
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Expand

/-!
# Finite Taylor projection in one coordinate

For a connection along d/dX, the truncated Taylor operator sends a section m
to the sum of (-X)^i ∇^i(m) / i! for 0 ≤ i < p. It is linear over the actual
subalgebra k[X^p]. The last derivative term vanishes when ∇^p = 0.
No finiteness, freeness or perfectness hypothesis is needed.
-/

open Polynomial GLCAmitsurConnection
namespace GLCAffineTaylor
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true

variable (k : Type u) [Field k] (p : ℕ)

/-- Coefficient-preserving substitution, including over imperfect fields. -/
abbrev scalars := (expand k p).range

variable {k} [CharP k p] {M : Type v} [AddCommGroup M] [Module k M]
  [Module k[X] M] [IsScalarTower k k[X] M] (D : Connection (derivative' (R := k)) M)

theorem scalars_closed (a : scalars k p) : derivative (a : k[X]) = 0 := by
  obtain ⟨f, hf⟩ := (expand k p).mem_range.mp a.property
  rw [← hf, derivative_expand, ← C_eq_natCast, CharP.cast_eq_zero k p, map_zero, zero_mul, mul_zero]

/-- The given operator is linear over the subalgebra of p-th powers of X. -/
def operator : M →ₗ[scalars k p] M where
  toFun := D.op
  map_add' := map_add D.op
  map_smul' a m := by
    change D.op ((a : k[X]) • m) = (a : k[X]) • D.op m
    rw [D.leibniz, derivative'_apply, scalars_closed, zero_smul, zero_add]

abbrev horizontals := LinearMap.ker (operator p D)

theorem mem_horizontals (m : M) : m ∈ horizontals p D ↔ D.op m = 0 := Iff.rfl

variable (k) in
def weight (i : ℕ) : k[X] := C (i.factorial : k)⁻¹ * (-X) ^ i

@[simp] theorem weight_zero : weight k 0 = 1 := by simp [weight]

theorem factorial_ne {i : ℕ} (hi : i < p) : (i.factorial : k) ≠ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi
      ((CharP.cast_eq_zero_iff k p _).mp h)) (ih (by omega))

private theorem cancel_factor {i : ℕ} (hi : i + 1 < p) :
    ((i + 1).factorial : k)⁻¹ * ((i : k) + 1) = (i.factorial : k)⁻¹ := by
  have hn : ((i + 1 : ℕ) : k) ≠ 0 := fun h =>
    Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi ((CharP.cast_eq_zero_iff k p _).mp h)
  rw [← Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hn, mul_one]

theorem weight_derivative {i : ℕ} (hi : i + 1 < p) :
    derivative (weight k (i + 1)) = - weight k i := by
  rw [weight, derivative_C_mul, derivative_pow_succ, derivative_neg, derivative_X,
    ← mul_assoc, ← mul_assoc, ← map_mul, cancel_factor p hi, mul_neg_one, weight]

theorem weight_succ {i : ℕ} (hi : i + 1 < p) :
    weight k (i + 1) * ((i + 1 : ℕ) : k[X]) = - (X * weight k i) := by
  rw [weight, ← C_eq_natCast, Nat.cast_succ, mul_right_comm, ← map_mul,
    cancel_factor p hi, pow_succ', weight, neg_mul, mul_neg, ← mul_assoc, mul_comm _ X, mul_assoc]

/-- The partial sum is defined even before imposing nilpotence. -/
def partialSum (q : ℕ) (m : M) : M :=
  ∑ i ∈ Finset.range q, weight k i • D.op^[i] m

private theorem partial_succ (q : ℕ) (m : M) :
    partialSum D (q + 1) m = partialSum D q m + weight k q • D.op^[q] m :=
  Finset.sum_range_succ _ _

private theorem differentiate_sum (m : M) {q : ℕ} (hq : q < p) :
    D.op (partialSum D (q + 1) m) = weight k q • D.op^[q + 1] m := by
  induction q with
  | zero => simp [partialSum]
  | succ q ih =>
    rw [partial_succ, map_add, ih (by omega), D.leibniz, derivative'_apply,
      weight_derivative p hq, neg_smul, ← add_assoc, add_neg_cancel, zero_add,
      Function.iterate_succ_apply' _ (q + 1)]

/-- The truncated Taylor operator, bundled over k[X^p]. -/
def projector : M →ₗ[scalars k p] M where
  toFun := partialSum D p
  map_add' x y := by
    have h (i : ℕ) : D.op^[i] (x + y) = D.op^[i] x + D.op^[i] y := by
      induction i with
      | zero => rfl
      | succ i ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [partialSum, h, smul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    have h (i : ℕ) : D.op^[i] (a • x) = a • D.op^[i] x := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
        exact map_smul (operator p D) a _
    change partialSum D p (a • x) = a • partialSum D p x
    unfold partialSum
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h, Subalgebra.smul_def, Subalgebra.smul_def, smul_comm]

theorem projector_apply (m : M) :
    projector p D m = ∑ i ∈ Finset.range p, weight k i • D.op^[i] m := rfl

variable [NeZero p]

theorem fixes (m : M) (hm : D.op m = 0) : projector p D m = m := by
  rw [projector_apply, Finset.sum_eq_single 0]
  · simp
  · rintro (_ | i) _ hi
    · exact (hi rfl).elim
    have hz (j : ℕ) : D.op^[j] (0 : M) = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    rw [Function.iterate_succ_apply, hm, hz, smul_zero]
  · simp [NeZero.pos p]

variable (hnil : ∀ x, D.op^[p] x = 0)
include hnil

theorem horizontal (m : M) : D.op (projector p D m) = 0 := by
  have hp := NeZero.pos p
  have h := differentiate_sum p D m (q := p - 1) (by omega)
  rw [Nat.sub_add_cancel hp, hnil, smul_zero] at h
  exact h

theorem idempotent (m : M) : projector p D (projector p D m) = projector p D m :=
  fixes p D _ (horizontal p D hnil m)

theorem range_projector : LinearMap.range (projector p D) = horizontals p D := by
  ext m
  exact ⟨fun ⟨x, hx⟩ => hx ▸ horizontal p D hnil x, fun hm => ⟨m, fixes p D m hm⟩⟩

end
end GLCAffineTaylor
