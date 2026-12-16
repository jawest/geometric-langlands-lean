import GLCLaurentOrder

/-!
# Finite-order operators with Laurent coefficients

Brackets with X extract the coefficient of each derivative power, up to
a factorial. This determines an operator of bounded order, hence also the
unique finite-order extension of an operator on polynomials.
-/

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
open LaurentPolynomial (T)
open GLCPolynomialWeyl (Weyl ordinary lower ordinary_lower differentialEquiv)

section Ring
variable (k : Type u) [CommRing k]
local notation "L" => LaurentPolynomial k

/-- Evaluate the j-fold coordinate bracket at 1. -/
def moment : ℕ → Op k →ₗ[k] L
  | 0 => { toFun := fun F => F 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | n + 1 => (moment n).comp (comm k (T 1))

theorem moment_zero (F : Op k) : moment k 0 F = F 1 := rfl

theorem moment_succ (j : ℕ) (F : Op k) :
    moment k (j+1) F = moment k j (comm k (T 1) F) := rfl

theorem moment_ext {n : ℕ} {F G : Op k} (hf : F ∈ orderLe k n) (hg : G ∈ orderLe k n)
    (h : ∀ j ≤ n, moment k j F = moment k j G) : F = G := by
  have h₀ : F 1 = G 1 := h 0 (Nat.zero_le n)
  induction n generalizing F G with
  | zero =>
    rw [centralizer k F ((order_zero_iff_X k F).mp hf),
      centralizer k G ((order_zero_iff_X k G).mp hg), h₀]
  | succ n ih =>
    have he : comm k (T 1) F = comm k (T 1) G :=
      ih ((order_succ_iff_X k _ _).mp hf) ((order_succ_iff_X k _ _).mp hg)
        (fun j hj => h (j+1) (Nat.succ_le_succ hj)) (h 1 (Nat.succ_le_succ (Nat.zero_le n)))
    have hz : comm k (T 1) (F-G) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    rw [centralizer k _ hz, LinearMap.sub_apply, h₀, sub_self, map_zero]

def term (j : ℕ) (p : L) : Op k := mult k p * (deriv k).toLinearMap ^ j

theorem term_zero (p : L) : term k 0 p = mult k p := by rw [term, pow_zero, mul_one]

theorem term_order (j : ℕ) (p : L) : term k j p ∈ orderLe k j := by
  induction j with
  | zero => rw [term_zero]; exact mult_order_zero k p
  | succ j ih =>
    rw [term, pow_succ, ← mul_assoc]
    exact order_mul k ih (order_deriv k)

theorem comm_term (j : ℕ) (p : L) :
    comm k (T 1) (term k (j+1) p) = (j+1) • term k j p := by
  have e (i : ℕ) : term k (i+1) p = term k i p * (deriv k).toLinearMap := by
    rw [term, term, pow_succ, mul_assoc]
  induction j with
  | zero =>
    rw [e, comm_mul, (order_zero k _).mp (term_order k 0 p), comm_X,
      zero_mul, zero_add, mul_one, zero_add, one_smul]
  | succ j ih =>
    rw [e (j+1), comm_mul, ih, comm_X, mul_one, smul_mul_assoc, ← e, succ_nsmul _ (j+1)]

theorem moment_term (i j : ℕ) (p : L) :
    moment k i (term k j p) = if i = j then i.factorial • p else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rw [moment_zero, term_zero, mult_apply, mul_one, if_pos rfl, Nat.factorial_zero, one_smul]
    | succ j =>
      rw [if_neg (Nat.zero_ne_add_one _), moment_zero, term, pow_succ, ← mul_assoc,
        Module.End.mul_apply, Derivation.coeFn_coe, Derivation.map_one_eq_zero, map_zero]
  | succ i ih =>
    cases j with
    | zero =>
      rw [moment_succ, (order_zero k _).mp (term_order k 0 p), map_zero,
        if_neg (Nat.succ_ne_zero _)]
    | succ j =>
      rw [moment_succ, comm_term, map_nsmul, ih]
      by_cases h : i = j
      · subst j
        rw [if_pos rfl, if_pos rfl, Nat.factorial_succ, mul_smul]
      · rw [if_neg h, smul_zero, if_neg (mt Nat.succ.inj h)]

/-- The ordered expansion with coefficients through degree n. -/
def expansion (n : ℕ) (a : ℕ → L) : Op k := ∑ j ∈ Finset.range (n+1), term k j (a j)

theorem expansion_order (n : ℕ) (a : ℕ → L) : expansion k n a ∈ orderLe k n :=
  Submodule.sum_mem _ fun _ hj => order_mono k
    (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) (term_order k _ _)

theorem moment_expansion (n : ℕ) (a : ℕ → L) (j : ℕ) (hj : j ≤ n) :
    moment k j (expansion k n a) = j.factorial • a j := by
  simp only [expansion, map_sum, moment_term]
  simp [Nat.lt_succ_of_le hj]

/-- Agreement on polynomials controls all coordinate brackets at 1. -/
theorem moment_congr {F G : Op k} (h : ∀ p : Polynomial k, F p.toLaurent = G p.toLaurent)
    (j : ℕ) : moment k j F = moment k j G := by
  induction j generalizing F G with
  | zero => simpa only [moment_zero, map_one] using h 1
  | succ j ih =>
    rw [moment_succ, moment_succ]
    apply ih
    intro p
    simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply]
    rw [← Polynomial.toLaurent_X, ← map_mul, h, h p]

theorem finite_ext (F G : finiteOrder k)
    (h : ∀ p : Polynomial k, F.val p.toLaurent = G.val p.toLaurent) : F = G := by
  obtain ⟨i,hi⟩ := F.property
  obtain ⟨j,hj⟩ := G.property
  exact Subtype.ext (moment_ext k (order_mono k (le_max_left i j) hi)
    (order_mono k (le_max_right i j) hj) fun n _ => moment_congr k h n)

end Ring

section CharZero
variable (k : Type u) [Field k] [CharZero k]
local notation "L" => LaurentPolynomial k

def coefficient (F : Op k) (j : ℕ) : L := (j.factorial : k)⁻¹ • moment k j F

theorem coefficient_expansion (n : ℕ) (a : ℕ → L) (j : ℕ) (hj : j ≤ n) :
    coefficient k (expansion k n a) j = a j := by
  have hj' : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [coefficient, moment_expansion k n a j hj, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, inv_mul_cancel₀ hj', one_smul]

theorem normal_form {n : ℕ} {F : Op k} (h : F ∈ orderLe k n) :
    expansion k n (coefficient k F) = F := by
  refine moment_ext k (expansion_order k _ _) h fun j hj => ?_
  have hj' : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [moment_expansion k n _ j hj, coefficient, ← Nat.cast_smul_eq_nsmul k,
    smul_smul, mul_inv_cancel₀ hj', one_smul]

theorem order_iff_expansion (n : ℕ) (F : Op k) :
    F ∈ orderLe k n ↔ ∃ a : ℕ → L, expansion k n a = F := by
  refine ⟨fun h => ⟨_, normal_form k h⟩, ?_⟩
  rintro ⟨a,rfl⟩
  exact expansion_order k n a

theorem action_injective : Function.Injective (action k) := by
  intro a b h
  apply GLCPolynomialWeyl.ordinary_injective k
  apply LinearMap.ext
  intro p
  apply Polynomial.toLaurent_injective
  rw [← action_polynomial, ← action_polynomial, h]

theorem action_order_iff (a : Weyl k) (n : ℕ) :
    action k a ∈ orderLe k n ↔ ordinary k a ∈ GLCPolynomialWeyl.orderLe k n := by
  induction n generalizing a with
  | zero =>
    rw [order_zero_iff_X, ← action_lower, ← map_zero (action k), (action_injective k).eq_iff]
    constructor
    · intro h
      have hz : GLCPolynomialWeyl.comm k Polynomial.X (ordinary k a) = 0 := by
        rw [← ordinary_lower, h, map_zero]
      exact (GLCPolynomialWeyl.order_zero_iff k _).mpr (GLCPolynomialWeyl.centralizer_X k _ hz)
    · intro h
      apply GLCPolynomialWeyl.ordinary_injective k
      rw [ordinary_lower, map_zero]
      exact (GLCPolynomialWeyl.order_zero k _).mp h _
  | succ n ih =>
    rw [order_succ_iff_X, ← action_lower, ih, ordinary_lower, GLCPolynomialWeyl.order_succ_iff_X]

/-- Restrict along the coordinate open X ≠ 0. -/
def restrict : GLCPolynomialWeyl.finiteOrder k →ₐ[k] finiteOrder k :=
  ((action k).codRestrict (finiteOrder k) (action_finite k)).comp
    (differentialEquiv k).symm.toAlgHom

theorem restrict_weyl (a : Weyl k) :
    (restrict k (differentialEquiv k a)).val = action k a := by
  change action k ((differentialEquiv k).symm _) = _
  rw [AlgEquiv.symm_apply_apply]

theorem restrict_apply (F : GLCPolynomialWeyl.finiteOrder k) (p : Polynomial k) :
    (restrict k F).val p.toLaurent = (F.val p).toLaurent := by
  obtain ⟨a,rfl⟩ := (differentialEquiv k).surjective F
  rw [restrict_weyl, GLCPolynomialWeyl.differentialEquiv_apply, action_polynomial]

theorem restrict_unique (F : GLCPolynomialWeyl.finiteOrder k) (G : finiteOrder k)
    (h : ∀ p : Polynomial k, G.val p.toLaurent = (F.val p).toLaurent) : G = restrict k F :=
  finite_ext k G _ fun p => (h p).trans (restrict_apply k F p).symm

theorem restrict_order_iff (F : GLCPolynomialWeyl.finiteOrder k) (n : ℕ) :
    (restrict k F).val ∈ orderLe k n ↔ F.val ∈ GLCPolynomialWeyl.orderLe k n := by
  obtain ⟨a,rfl⟩ := (differentialEquiv k).surjective F
  rw [restrict_weyl, GLCPolynomialWeyl.differentialEquiv_apply, action_order_iff]

theorem restrict_injective : Function.Injective (restrict k) := by
  intro F G h
  apply Subtype.ext
  apply LinearMap.ext
  intro p
  apply Polynomial.toLaurent_injective
  rw [← restrict_apply, ← restrict_apply, h]

/-- No new Laurent coefficients appear on restriction of a polynomial operator. -/
theorem coefficient_restrict (F : GLCPolynomialWeyl.finiteOrder k) (j : ℕ) :
    coefficient k (restrict k F).val j =
      ((j.factorial : k)⁻¹ • GLCPolynomialWeyl.moment k j F.val).toLaurent := by
  obtain ⟨a,rfl⟩ := (differentialEquiv k).surjective F
  rw [restrict_weyl, GLCPolynomialWeyl.differentialEquiv_apply, coefficient]
  have he : moment k j (action k a) =
      (GLCPolynomialWeyl.moment k j (ordinary k a)).toLaurent := by
    induction j generalizing a with
    | zero =>
      rw [moment_zero, GLCPolynomialWeyl.moment, ← action_polynomial, Polynomial.toLaurent_one]
    | succ j ih =>
      rw [moment_succ, ← action_lower, ih, ordinary_lower, GLCPolynomialWeyl.moment]
  rw [he]
  exact (map_smul Polynomial.toLaurentAlg _ _).symm

end CharZero
end
end GLCLaurent
