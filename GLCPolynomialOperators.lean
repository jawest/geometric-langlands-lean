import GLCPolynomialOrder
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The first Weyl algebra and polynomial differential operators

Successive commutators with X, evaluated at 1, read off each polynomial
coefficient with a factorial multiplier. In characteristic zero over a
field this gives faithfulness. Integrating the lowered PBW expansion and
correcting by multiplication gives surjectivity at each order.
-/

namespace GLCPolynomialWeyl
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

section Lower
variable (k : Type u) [CommRing k]

theorem D_pow_X (n : ℕ) :
    D k ^ (n + 1) * X k = X k * D k ^ (n + 1) + (n + 1) • D k ^ n := by
  induction n with
  | zero => simp [DX]
  | succ n ih =>
    rw [pow_succ (D k) (n + 1), mul_assoc, DX, mul_add, ← mul_assoc, ih, add_mul, mul_assoc,
      smul_mul_assoc, mul_one, ← pow_succ (D k) n, add_assoc]
    simp only [succ_nsmul]

/-- Bracket with X in the presented algebra, in the order aX - Xa. -/
def lower : Weyl k →ₗ[k] Weyl k :=
  LinearMap.mulRight k (X k) - LinearMap.mulLeft k (X k)

theorem lower_ordered_zero (i : ℕ) : lower k (ordered k (i,0)) = 0 := by
  change X k ^ i * D k ^ 0 * X k - X k * (X k ^ i * D k ^ 0) = 0
  rw [pow_zero, mul_one, ← pow_succ, ← pow_succ', sub_self]

theorem lower_ordered_succ (i j : ℕ) :
    lower k (ordered k (i,j+1)) = (j+1) • ordered k (i,j) := by
  change X k ^ i * D k ^ (j+1) * X k - X k * (X k ^ i * D k ^ (j+1)) =
    (j+1) • (X k ^ i * D k ^ j)
  rw [mul_assoc, D_pow_X, mul_add, mul_smul_comm, ← mul_assoc, ← pow_succ, ← mul_assoc (X k) (X k ^ i), ← pow_succ',
    add_sub_cancel_left]

theorem ordinary_lower (a : Weyl k) :
    ordinary k (lower k a) = comm k Polynomial.X (ordinary k a) := by
  change ordinary k (a * X k - X k * a) = _
  rw [map_sub, map_mul, map_mul, ordinary_X, comm_apply]

theorem coefficient_lower (a : Weyl k) (i j : ℕ) :
    coefficient k (i,j) (lower k a) = (j+1) • coefficient k (i,j+1) a := by
  have he : (coefficient k (i,j)).comp (lower k) = (j+1) • coefficient k (i,j+1) := by
    apply (pbwBasis k).ext
    rintro ⟨r,s⟩
    rw [pbwBasis_apply, LinearMap.comp_apply, LinearMap.smul_apply]
    cases s with
    | zero => simp [lower_ordered_zero, coefficient_ordered]
    | succ s =>
      rw [lower_ordered_succ, map_nsmul, coefficient_ordered, coefficient_ordered]
      by_cases hs : s = j
      · subst s
        simp
      · simp [hs]
  exact LinearMap.congr_fun he a

theorem ordinary_at_one (a : Weyl k) (i : ℕ) :
    (ordinary k a 1).coeff i = coefficient k (i,0) a := by
  have ha : a ∈ Submodule.span k (Set.range (ordered k)) := by rw [span_ordered]; trivial
  induction ha using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, LinearMap.add_apply, Polynomial.coeff_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, LinearMap.smul_apply, Polynomial.coeff_smul, hx]
  | mem x hx =>
    obtain ⟨⟨r,s⟩,rfl⟩ := hx
    rw [coefficient_ordered]
    change (ordinary k (X k ^ r * D k ^ s) 1).coeff i = _
    cases s with
    | zero =>
      rw [pow_zero, mul_one, map_pow, ordinary_X, ← map_pow, mult_apply, mul_one]
      simp [Polynomial.coeff_X_pow, eq_comm]
    | succ s =>
      rw [pow_succ, ← mul_assoc, map_mul, Module.End.mul_apply, ordinary_D]
      simp

/-- Apply n successive brackets with the coordinate and evaluate on 1. -/
def moment : ℕ → Operator k → Polynomial k
  | 0, T => T 1
  | n + 1, T => moment n (comm k Polynomial.X T)

/-- No division and no characteristic assumption in this identity. -/
theorem moment_coeff (a : Weyl k) (i j : ℕ) :
    (moment k j (ordinary k a)).coeff i =
      (Nat.factorial j : k) * coefficient k (i,j) a := by
  induction j generalizing a with
  | zero => simp [moment, ordinary_at_one]
  | succ j ih =>
    rw [moment, ← ordinary_lower, ih, coefficient_lower, nsmul_eq_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_left_comm, mul_assoc]

theorem moment_too_high {n : ℕ} {T : Operator k} (h : T ∈ orderLe k n) :
    moment k (n+1) T = 0 := by
  induction n generalizing T with
  | zero => simp only [moment, (order_zero k _).mp h, LinearMap.zero_apply]
  | succ n ih =>
    rw [moment]
    exact ih ((order_succ k _ _).mp h _)

end Lower

section CharacteristicZero
variable (k : Type u) [Field k] [CharZero k]

/-- Recover every PBW coefficient directly from the ordinary action. -/
theorem read_coefficient (a : Weyl k) (i j : ℕ) :
    coefficient k (i,j) a = (moment k j (ordinary k a)).coeff i / (Nat.factorial j : k) := by
  have hn : (Nat.factorial j : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [moment_coeff, mul_comm, mul_div_cancel_right₀ _ hn]

theorem ordinary_injective : Function.Injective (ordinary k) := by
  intro a b hab
  apply (pbwBasis k).ext_elem_iff.mpr
  rintro ⟨i,j⟩
  change (pbwBasis k).coord (i,j) a = (pbwBasis k).coord (i,j) b
  rw [← coefficient_eq_coord, read_coefficient, read_coefficient k b, hab]

/-- Integrate with respect to D on the ordered span. Characteristic zero
over a field allows the step dividing by the positive integer j+1. -/
theorem raise_order {n : ℕ} {a : Weyl k} (ha : a ∈ pbwLe k n) :
    ∃ b ∈ pbwLe k (n+1), lower k b = a := by
  unfold pbwLe at ha
  induction ha using Submodule.span_induction with
  | zero => exact ⟨0, (pbwLe k _).zero_mem, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, rfl⟩ := hx
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨s+t, (pbwLe k _).add_mem hs ht, map_add _ _ _⟩
  | smul c x _ hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    exact ⟨c • s, (pbwLe k _).smul_mem _ hs, map_smul _ _ _⟩
  | mem a ha =>
    obtain ⟨i,j,hj,rfl⟩ := ha
    have hn : ((j+1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    refine ⟨((j+1 : ℕ) : k)⁻¹ • ordered k (i,j+1),
      (pbwLe k _).smul_mem _ (ordered_mem k i (Nat.succ_le_succ hj)), ?_⟩
    rw [map_smul, lower_ordered_succ, ← Nat.cast_smul_eq_nsmul k (j+1),
      smul_smul, inv_mul_cancel₀ hn, one_smul]

omit [CharZero k] in
private theorem mult_preimage (n : ℕ) (p : Polynomial k) :
    ∃ a ∈ pbwLe k n, ordinary k a = mult k p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha, ea⟩ := hp
    obtain ⟨b, hb, eb⟩ := hq
    exact ⟨a+b, (pbwLe k _).add_mem ha hb, by rw [map_add, ea, eb, map_add]⟩
  | monomial i c =>
    refine ⟨c • ordered k (i,0), (pbwLe k _).smul_mem _ (ordered_mem k i (Nat.zero_le n)), ?_⟩
    change ordinary k (c • (X k ^ i * D k ^ 0)) = _
    rw [pow_zero, mul_one, map_smul, map_pow, ordinary_X, ← map_pow,
      ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul]

/-- Lift a primitive of the coordinate commutator. Its error commutes
with X and is therefore multiplication by a polynomial. -/
private theorem lift_step (n : ℕ) (T : Operator k) {a : Weyl k}
    (ha : a ∈ pbwLe k n) (he : ordinary k a = comm k Polynomial.X T) :
    ∃ b ∈ pbwLe k (n+1), ordinary k b = T := by
  obtain ⟨b,hb,hb'⟩ := raise_order k ha
  have hz : comm k Polynomial.X (T - ordinary k b) = 0 := by
    rw [map_sub, ← ordinary_lower, hb', he, sub_self]
  obtain ⟨c,hc,hc'⟩ := mult_preimage k (n+1) ((T - ordinary k b) 1)
  refine ⟨c+b, (pbwLe k _).add_mem hc hb, ?_⟩
  rw [map_add, hc', ← centralizer_X k _ hz, sub_add_cancel]

/-- Surjectivity at each level of the commutator filtration. -/
theorem filtered_surjective (n : ℕ) (T : Operator k) (h : T ∈ orderLe k n) :
    ∃ a ∈ pbwLe k n, ordinary k a = T := by
  induction n generalizing T with
  | zero =>
    obtain ⟨a,ha,he⟩ := mult_preimage k 0 (T 1)
    exact ⟨a,ha,he.trans ((order_zero_iff k T).mp h).symm⟩
  | succ n ih =>
    obtain ⟨a,ha,he⟩ := ih _ ((order_succ k _ _).mp h Polynomial.X)
    exact lift_step k n T ha he

theorem ordinary_order_iff (a : Weyl k) (n : ℕ) :
    ordinary k a ∈ orderLe k n ↔ a ∈ pbwLe k n := by
  refine ⟨fun h => ?_, ordinary_order k⟩
  obtain ⟨b,hb,he⟩ := filtered_surjective k n _ h
  exact (ordinary_injective k he) ▸ hb

/-- The single coordinate commutator is a complete successor-order test. -/
theorem order_succ_iff_X (T : Operator k) (n : ℕ) :
    T ∈ orderLe k (n+1) ↔ comm k Polynomial.X T ∈ orderLe k n := by
  refine ⟨fun h => (order_succ k n T).mp h _, fun h => ?_⟩
  obtain ⟨a,ha,he⟩ := filtered_surjective k n _ h
  obtain ⟨b,hb,rfl⟩ := lift_step k n T ha he
  exact ordinary_order k hb

/-- The algebra of all endomorphisms of finite commutator order on k[X]. -/
def differentialEquiv : Weyl k ≃ₐ[k] finiteOrder k :=
  AlgEquiv.ofBijective (toFiniteOrder k) (by
    constructor
    · intro a b h
      exact ordinary_injective k (congrArg Subtype.val h)
    · rintro ⟨T, n, hn⟩
      obtain ⟨a,_,ha⟩ := filtered_surjective k n T hn
      exact ⟨a, Subtype.ext ha⟩)

theorem differentialEquiv_apply (a : Weyl k) :
    (differentialEquiv k a).val = ordinary k a := rfl

theorem inverse_coefficient (T : finiteOrder k) (i j : ℕ) :
    coefficient k (i,j) ((differentialEquiv k).symm T) =
      (moment k j T.val).coeff i / (Nat.factorial j : k) := by
  rw [read_coefficient, ← differentialEquiv_apply, AlgEquiv.apply_symm_apply]

end CharacteristicZero
end
end GLCPolynomialWeyl
