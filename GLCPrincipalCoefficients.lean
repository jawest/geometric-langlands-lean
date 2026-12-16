import GLCPrincipalRestriction

/-!
# Coefficient functions on a principal open

In order at most n, the n+1 coefficients of the localized derivative
powers give linear coordinates. Under further restriction these transform
by the scalar map. Composition takes orders i and j to order at most i+j.
-/

namespace GLCPrincipal
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]

/-- Regard a bounded operator as a finite-order operator. -/
def forgetBound {n : ℕ} (F : orderLe k R n) : finiteOrder k R := ⟨F.val,n,F.property⟩

def composeBound {i j : ℕ} (F : orderLe k R i) (G : orderLe k R j) :
    orderLe k R (i+j) := ⟨F.val * G.val, order_mul k R F.property G.property⟩

variable [Algebra (Polynomial k) R]
local notation "x₀" => algebraMap (Polynomial k) R Polynomial.X

/-- Evaluate the j-fold coordinate bracket at 1. -/
def moment : ℕ → Op k R →ₗ[k] R
  | 0 => { toFun := fun F => F 1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  | n + 1 => (moment n).comp (comm k R x₀)

theorem moment_zero (F : Op k R) : moment k R 0 F = F 1 := rfl

theorem moment_succ (j : ℕ) (F : Op k R) :
    moment k R (j+1) F = moment k R j (comm k R x₀ F) := rfl

/-- The j-th normalized coefficient, using the bracket [F,X]. -/
def coeff (F : Op k R) (j : ℕ) : R := (j.factorial : k)⁻¹ • moment k R j F

variable [IsScalarTower k (Polynomial k) R] (g : Polynomial k) [IsLocalization.Away g R]

include g in
theorem moment_ext {n : ℕ} {F G : Op k R} (hf : F ∈ orderLe k R n) (hg : G ∈ orderLe k R n)
    (h : ∀ j ≤ n, moment k R j F = moment k R j G) : F = G := by
  induction n generalizing F G with
  | zero =>
    have h₀ : F 1 = G 1 := h 0 (Nat.zero_le _)
    rw [centralizer k R g F ((order_zero k R F).mp hf _),
      centralizer k R g G ((order_zero k R G).mp hg _), h₀]
  | succ n ih =>
    have h₀ : F 1 = G 1 := h 0 (Nat.zero_le _)
    have he : comm k R x₀ F = comm k R x₀ G :=
      ih ((order_succ k R _ _).mp hf _) ((order_succ k R _ _).mp hg _)
        (fun j hj => h (j+1) (Nat.succ_le_succ hj))
    have hz : comm k R x₀ (F-G) = 0 := by rw [map_sub, he, sub_self]
    apply sub_eq_zero.mp
    rw [centralizer k R g _ hz, LinearMap.sub_apply, h₀, sub_self, map_zero]

theorem moment_term (i j : ℕ) (p : R) :
    moment k R i (term k R g j p) = if i = j then i.factorial • p else 0 := by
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
      rw [moment_succ, (order_zero k R _).mp (term_order k R g 0 p), map_zero,
        if_neg (Nat.succ_ne_zero _)]
    | succ j =>
      rw [moment_succ, comm_term, map_nsmul, ih]
      by_cases h : i = j
      · subst j
        rw [if_pos rfl, if_pos rfl, Nat.factorial_succ, mul_smul]
      · rw [if_neg h, smul_zero, if_neg (mt Nat.succ.inj h)]

def assemble (n : ℕ) (a : Fin (n+1) → R) : orderLe k R n :=
  ⟨∑ j, term k R g j.val (a j), Submodule.sum_mem _ fun j _ =>
    order_mono k R (Nat.le_of_lt_succ j.isLt) (term_order k R g _ _)⟩

variable [CharZero k]

theorem coeff_assemble (n : ℕ) (a : Fin (n+1) → R) (j : Fin (n+1)) :
    coeff k R (assemble k R g n a).val j.val = a j := by
  have e : moment k R j.val (assemble k R g n a).val = j.val.factorial • a j := by
    simp only [assemble, map_sum, moment_term, Fin.val_inj]
    simp
  have hn : (j.val.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [coeff, e, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ hn, one_smul]

include g in
theorem coeff_ext {n : ℕ} {F G : orderLe k R n}
    (h : ∀ j : Fin (n+1), coeff k R F.val j.val = coeff k R G.val j.val) : F = G := by
  refine Subtype.ext (moment_ext k R g F.property G.property fun j hj => ?_)
  have hn : (j.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (smul_right_injective R (inv_ne_zero hn)) (h ⟨j,Nat.lt_succ_of_le hj⟩)

/-- Linear coordinates on the filtration level. -/
def coeffEquiv (n : ℕ) : orderLe k R n ≃ₗ[k] (Fin (n+1) → R) where
  toFun F j := coeff k R F.val j.val
  invFun := assemble k R g n
  left_inv F := coeff_ext k R g fun j => coeff_assemble k R g n _ j
  right_inv a := funext (coeff_assemble k R g n a)
  map_add' F G := by
    funext j
    change coeff k R (F.val + G.val) j.val = _ + _
    rw [coeff, map_add, smul_add]
    rfl
  map_smul' c F := by
    funext j
    change coeff k R (c • F.val) j.val = c • coeff k R F.val j.val
    rw [coeff, coeff, map_smul, smul_comm]

variable (S : Type u) [CommRing S] [Algebra k S] [Algebra (Polynomial k) S]
  [IsScalarTower k (Polynomial k) S] (h : Polynomial k) [IsLocalization.Away h S]
  (f : R →ₐ[Polynomial k] S)

/-- Restriction of a single filtration level, as a linear map. -/
def boundMap (n : ℕ) : orderLe k R n →ₗ[k] orderLe k S n where
  toFun F := ⟨(transition k R g S h f (forgetBound k R F)).val,
    transition_order k R g S h f (F := forgetBound k R F) F.property⟩
  map_add' F G := Subtype.ext (congrArg (fun z : finiteOrder k S => z.val)
    (map_add (transition k R g S h f) (forgetBound k R F) (forgetBound k R G)))
  map_smul' c F := Subtype.ext (congrArg (fun z : finiteOrder k S => z.val)
    (map_smul (transition k R g S h f) c (forgetBound k R F)))

theorem boundMap_apply {n : ℕ} (F : orderLe k R n) (x : R) :
    (boundMap k R g S h f n F).val (f x) = f (F.val x) :=
  transition_apply k R g S h f (forgetBound k R F) x

theorem boundMap_compose {i j : ℕ} (F : orderLe k R i) (G : orderLe k R j) :
    boundMap k R g S h f (i+j) (composeBound k R F G) =
      composeBound k S (boundMap k R g S h f i F) (boundMap k R g S h f j G) :=
  Subtype.ext (congrArg (fun z : finiteOrder k S => z.val)
    (map_mul (transition k R g S h f) (forgetBound k R F) (forgetBound k R G)))

omit [CharZero k] [IsScalarTower k (Polynomial k) R] [IsScalarTower k (Polynomial k) S] in
theorem moment_map {F : Op k R} {G : Op k S} (e : ∀ x, G (f x) = f (F x)) (j : ℕ) :
    moment k S j G = f (moment k R j F) := by
  induction j generalizing F G with
  | zero =>
    rw [moment_zero, moment_zero, ← e, map_one f]
  | succ j ih =>
    rw [moment_succ, moment_succ]
    apply ih
    intro x
    simp only [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, mult_apply]
    rw [← f.commutes Polynomial.X, ← map_mul, e, e x, map_sub, map_mul f x₀]

theorem coeff_boundMap {n : ℕ} (F : orderLe k R n) (j : ℕ) :
    coeff k S (boundMap k R g S h f n F).val j = f (coeff k R F.val j) := by
  rw [coeff, coeff, moment_map k R S f (boundMap_apply k R g S h f F)]
  exact (map_smul (f.restrictScalars k) _ _).symm

end
end GLCPrincipal
