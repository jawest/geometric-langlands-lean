import GLCAffineTaylor

/-!
# Recovering the horizontal coefficients

The sum of the p translates X^i H is direct. The inverse extracts the
i-th coefficient by applying the projector to ∇^i and dividing by i!.
Both maps are linear over k[X^p].
-/

open Polynomial GLCAmitsurConnection
namespace GLCAffineTaylor
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true

variable {k : Type u} [Field k] (p : ℕ) [CharP k p] {M : Type v} [AddCommGroup M]
  [Module k M] [Module k[X] M] [IsScalarTower k k[X] M]
  (D : Connection (derivative' (R := k)) M)

private theorem iterate_X (m : M) (i : ℕ) :
    D.op^[i + 1] ((X : k[X]) • m) =
      (i + 1) • D.op^[i] m + (X : k[X]) • D.op^[i + 1] m := by
  induction i with
  | zero => simp [D.leibniz]
  | succ i ih =>
    rw [Function.iterate_succ_apply' _ (i + 1), ih, map_add, map_nsmul, D.leibniz,
      derivative'_apply, derivative_X, one_smul, ← add_assoc, succ_nsmul _ (i + 1)]
    simp only [Function.iterate_succ_apply']

private theorem partial_X (m : M) {i : ℕ} (hi : i < p) :
    partialSum D (i + 1) ((X : k[X]) • m) =
      (X : k[X]) • weight k i • D.op^[i] m := by
  induction i with
  | zero => simp [partialSum]
  | succ i ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ih (by omega), iterate_X,
      smul_add, ← Nat.cast_smul_eq_nsmul k[X], ← mul_smul (weight k (i + 1)), weight_succ p hi, neg_smul,
      mul_smul, ← add_assoc, add_neg_cancel, zero_add, smul_comm]

private theorem iterate_horizontal {m : M} (hm : D.op m = 0) (f : k[X]) (i : ℕ) :
    D.op^[i] (f • m) = derivative^[i] f • m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, D.leibniz, derivative'_apply, hm,
      smul_zero, add_zero, Function.iterate_succ_apply' derivative]

variable [NeZero p]

/-- Multiplication by X leaves only the top Taylor term. -/
theorem projector_X (m : M) :
    projector p D ((X : k[X]) • m) =
      (X : k[X]) • weight k (p - 1) • D.op^[p - 1] m := by
  have hp := NeZero.pos p
  have e := partial_X p D m (i := p - 1) (by omega)
  rw [Nat.sub_add_cancel hp] at e
  exact e

theorem kills_positive {m : M} (hm : D.op m = 0) {i : ℕ} (hi : 0 < i) (hip : i < p) :
    projector p D ((X : k[X]) ^ i • m) = 0 := by
  obtain _ | i := i
  · omega
  rw [pow_succ', mul_smul, projector_X, iterate_horizontal D hm,
    iterate_derivative_eq_zero (by rw [natDegree_X_pow]; omega), zero_smul,
    smul_zero, smul_zero]

private def constant (a : k) : scalars k p :=
  ⟨C a, (expand k p).mem_range.mpr ⟨C a, expand_C _ _⟩⟩

omit [NeZero p] in
private theorem projector_C (a : k) (m : M) :
    projector p D (C a • m) = C a • projector p D m :=
  map_smul (projector p D) (constant p a) m

/-- The i-th normalized derivative followed by projection to horizontals. -/
def coefficient (i : Fin p) : M →ₗ[scalars k p] M :=
  constant p (i.val.factorial : k)⁻¹ • (projector p D).comp ((operator p D) ^ i.val)

omit [NeZero p] in
theorem coefficient_apply (i : Fin p) (m : M) :
    coefficient p D i m = C (i.val.factorial : k)⁻¹ • projector p D (D.op^[i.val] m) := by
  rw [coefficient, LinearMap.smul_apply, LinearMap.comp_apply, Module.End.pow_apply]
  rfl

/-- The coefficient maps separate the p monomial translates. -/
theorem coefficient_monomial (i j : Fin p) {m : M} (hm : D.op m = 0) :
    coefficient p D i ((X : k[X]) ^ j.val • m) = if i = j then m else 0 := by
  rw [coefficient_apply, iterate_horizontal D hm, iterate_derivative_X_pow_eq_C_mul,
    mul_smul, projector_C]
  split
  next e =>
    subst j
    rw [Nat.descFactorial_self, Nat.sub_self, pow_zero, one_smul, fixes p D m hm,
      ← mul_smul, ← map_mul, inv_mul_cancel₀ (factorial_ne p i.isLt), map_one, one_smul]
  next h =>
    rcases lt_or_gt_of_ne (mt Fin.ext h) with hlt | hgt
    · rw [kills_positive p D hm (Nat.sub_pos_of_lt hlt)
        ((Nat.sub_le _ _).trans_lt j.isLt), smul_zero, smul_zero]
    · rw [Nat.descFactorial_of_lt hgt, Nat.cast_zero, map_zero, zero_smul, smul_zero]

variable (hnil : ∀ x, D.op^[p] x = 0)

/-- The sum map uses the ordinary monomials, with no factorials in the basis. -/
def assemble : (Fin p → horizontals p D) →ₗ[scalars k p] M where
  toFun h := ∑ i : Fin p, (X : k[X]) ^ i.val • (h i).val
  map_add' a b := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' a h := by
    simp only [Pi.smul_apply, Submodule.coe_smul_of_tower, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (X : k[X]) ^ i.val • (a : k[X]) • (h i).val =
      (a : k[X]) • (X : k[X]) ^ i.val • (h i).val
    rw [smul_comm]

theorem coefficient_assemble (h : Fin p → horizontals p D) (i : Fin p) :
    coefficient p D i (assemble p D h) = (h i).val := by
  change coefficient p D i (∑ j : Fin p, (X : k[X]) ^ j.val • (h j).val) = _
  rw [map_sum, Finset.sum_eq_single i]
  · rw [coefficient_monomial p D i i (h i).property, if_pos rfl]
  · intro j _ hj
    rw [coefficient_monomial p D i j (h j).property, if_neg (Ne.symm hj)]
  · simp

include hnil in
private theorem joint_injective (m : M) (h : ∀ i : Fin p, coefficient p D i m = 0) :
    m = 0 := by
  suffices ∀ n ≤ p, D.op^[n] m = 0 → m = 0 from this p le_rfl (hnil m)
  intro n hn he
  induction n with
  | zero => exact he
  | succ n ih =>
    apply ih (by omega)
    rw [Function.iterate_succ_apply'] at he
    have e := h ⟨n, hn⟩
    rw [coefficient_apply] at e
    change C (n.factorial : k)⁻¹ • projector p D (D.op^[n] m) = 0 at e
    have e' := congrArg (fun x : M => C (n.factorial : k) • x) e
    dsimp only at e'
    rw [fixes p D _ he, ← mul_smul, ← map_mul, mul_inv_cancel₀ (factorial_ne p hn),
      map_one, one_smul, smul_zero] at e'
    exact e'

include hnil in
theorem coefficient_horizontal (i : Fin p) (m : M) :
    coefficient p D i m ∈ horizontals p D := by
  rw [mem_horizontals, coefficient_apply, D.leibniz, derivative'_apply, derivative_C,
    horizontal p D hnil, zero_smul, smul_zero, add_zero]

/-- The p copies of the horizontal submodule give the entire module over k[X^p]. -/
def decomposition : (Fin p → horizontals p D) ≃ₗ[scalars k p] M where
  __ := assemble p D
  invFun m i := ⟨coefficient p D i m, coefficient_horizontal p D hnil i m⟩
  left_inv h := by
    funext i
    exact Subtype.ext (coefficient_assemble p D h i)
  right_inv m := by
    let h : Fin p → horizontals p D :=
      fun i => ⟨coefficient p D i m, coefficient_horizontal p D hnil i m⟩
    change assemble p D h = m
    apply sub_eq_zero.mp
    apply joint_injective p D hnil
    intro i
    rw [map_sub, coefficient_assemble]
    exact sub_self _

theorem decomposition_apply (h : Fin p → horizontals p D) :
    decomposition p D hnil h = ∑ i : Fin p, (X : k[X]) ^ i.val • (h i).val := rfl

theorem decomposition_symm (m : M) (i : Fin p) :
    ((decomposition p D hnil).symm m i).val =
      C (i.val.factorial : k)⁻¹ • projector p D (D.op^[i.val] m) :=
  coefficient_apply p D i m

/-- On the regular module the actual derivative has zero p-th iterate. -/
theorem regular_nilpotent (f : k[X]) :
    (regular (derivative' (R := k))).op^[p] f = 0 := by
  change derivative^[p] f = 0
  have hz : (p.factorial : k) = 0 :=
    (CharP.cast_eq_zero_iff k p _).mpr (Nat.dvd_factorial (NeZero.pos p) le_rfl)
  rw [iterate_derivative_eq_factorial_smul_sum, ← Nat.cast_smul_eq_nsmul k, hz, zero_smul]

end
end GLCAffineTaylor
