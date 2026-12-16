import GLCLaurentOperators
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Coordinate change for Laurent differential operators

Conjugation by X ↦ X⁻¹ is an involution of the filtered operator algebra.
The first two powers of the transported derivative are computed in X coordinates.
-/

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open LaurentPolynomial (T invert involutive_invert invert_T)
variable (k : Type u) [CommRing k]
local notation "L" => LaurentPolynomial k

/-- Conjugation on all linear endomorphisms of the Laurent ring. -/
def conjugate : Op k ≃ₐ[k] Op k :=
  (invert (R := k)).toLinearEquiv.algConj k

theorem conjugate_apply (F : Op k) (p : L) :
    conjugate k F p = invert (F (invert p)) := rfl

theorem conjugate_twice (F : Op k) : conjugate k (conjugate k F) = F := by
  refine LinearMap.ext fun p => ?_
  rw [conjugate_apply, conjugate_apply, involutive_invert p, involutive_invert]

theorem conjugate_mult (p : L) : conjugate k (mult k p) = mult k (invert p) := by
  refine LinearMap.ext fun q => ?_
  rw [conjugate_apply, mult_apply, map_mul, involutive_invert, mult_apply]

theorem comm_conjugate (p : L) (F : Op k) :
    comm k p (conjugate k F) = conjugate k (comm k (invert p) F) := by
  rw [comm_apply, comm_apply, map_sub, map_mul, map_mul, conjugate_mult, involutive_invert]

theorem conjugate_order {n : ℕ} {F : Op k} (h : F ∈ orderLe k n) :
    conjugate k F ∈ orderLe k n := by
  induction n generalizing F with
  | zero =>
    apply (order_zero k _).mpr
    intro p
    rw [comm_conjugate, (order_zero k _).mp h, map_zero]
  | succ n ih =>
    apply (order_succ k _ _).mpr
    intro p
    rw [comm_conjugate]
    exact ih ((order_succ k _ _).mp h _)

theorem conjugate_order_iff (n : ℕ) (F : Op k) :
    conjugate k F ∈ orderLe k n ↔ F ∈ orderLe k n := by
  refine ⟨fun h => ?_, conjugate_order k⟩
  simpa only [conjugate_twice] using conjugate_order k h

/-- Change coordinates on the finite-order subalgebra. -/
def change : finiteOrder k ≃ₐ[k] finiteOrder k := by
  let f := ((conjugate k).toAlgHom.comp (finiteOrder k).val).codRestrict
    (finiteOrder k) (by
      intro F
      obtain ⟨n,h⟩ := F.property
      exact ⟨n, conjugate_order k h⟩)
  have h : Function.Involutive f := fun F => Subtype.ext (conjugate_twice k F.val)
  exact AlgEquiv.ofBijective f h.bijective

theorem change_val (F : finiteOrder k) : (change k F).val = conjugate k F.val := rfl

theorem change_twice (F : finiteOrder k) : change k (change k F) = F :=
  Subtype.ext (conjugate_twice k F.val)

theorem change_order_iff (n : ℕ) (F : finiteOrder k) :
    (change k F).val ∈ orderLe k n ↔ F.val ∈ orderLe k n :=
  conjugate_order_iff k n F.val

/-- Under Y = X⁻¹, the Y derivative is −X² ∂X. -/
theorem conjugate_deriv :
    conjugate k (deriv k).toLinearMap = -(mult k (T 2) * (deriv k).toLinearMap) := by
  have hc : comm k (T 1) (conjugate k (deriv k).toLinearMap +
      mult k (T 2) * (deriv k).toLinearMap) = 0 := by
    rw [map_add, comm_conjugate, invert_T, comm_inv, map_neg, conjugate_mult, invert_T,
      neg_neg, comm_mul, (order_zero k _).mp (mult_order_zero k _), zero_mul, zero_add,
      comm_X, mul_one, neg_add_cancel]
  apply eq_neg_of_add_eq_zero_left
  rw [centralizer k _ hc, LinearMap.add_apply, conjugate_apply, map_one, Module.End.mul_apply,
    Derivation.coeFn_coe, Derivation.map_one_eq_zero, map_zero, map_zero, add_zero, map_zero]

theorem deriv_sq_coord : deriv k (T 2) = T 1 + T 1 := by
  have e : (T 2 : L) = T 1 * T 1 := LaurentPolynomial.T_add 1 1
  rw [e, Derivation.leibniz, deriv_X, smul_eq_mul, mul_one]

/-- The first-order correction in ∂Y² is +2X³ ∂X. -/
theorem conjugate_deriv_sq :
    conjugate k ((deriv k).toLinearMap ^ 2) =
      term k 2 (T 4) + term k 1 (T 3 + T 3) := by
  have h := sub_eq_iff_eq_add.mp ((comm_apply k (T 2) (deriv k).toLinearMap).symm.trans
    (comm_deriv k (T 2)))
  rw [deriv_sq_coord] at h
  rw [map_pow, conjugate_deriv, pow_two]
  have e (F : Op k) : -F * -F = F * F := by
    refine LinearMap.ext fun p => ?_
    rw [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg,
      Module.End.mul_apply]
  rw [e]
  rw [mul_assoc, ← mul_assoc (deriv k).toLinearMap,
    h, add_mul, mul_add, add_comm, term, term, pow_one, pow_two]
  simp only [← mul_assoc, ← map_mul, mul_add, ← LaurentPolynomial.T_add]
  rfl

end
end GLCLaurent
