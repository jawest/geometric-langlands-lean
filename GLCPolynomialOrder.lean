import GLCPolynomialWeylPBW

/-!
# Commutator order of operators on a polynomial ring

Order at most n means that every (n+1)-fold commutator with
polynomial multiplication vanishes. These spaces form a multiplicative
filtration. We compare it to the ordinary action D = d/dX, without
the auxiliary variable used in the PBW proof.
-/

namespace GLCPolynomialWeyl
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [CommRing k]

abbrev Operator := Module.End k (Polynomial k)

/-- Left multiplication in the polynomial ring. -/
def mult : Polynomial k →ₐ[k] Operator k := multiply

theorem mult_apply (p q : Polynomial k) : mult k p q = p * q := rfl

/-- The commutator [T,m_p], linear in T. -/
def comm (p : Polynomial k) : Operator k →ₗ[k] Operator k :=
  LinearMap.mulRight k (mult k p) - LinearMap.mulLeft k (mult k p)

theorem comm_apply (p : Polynomial k) (T : Operator k) :
    comm k p T = T * mult k p - mult k p * T := rfl

theorem comm_mul (p : Polynomial k) (S T : Operator k) :
    comm k p (S * T) = comm k p S * T + S * comm k p T := by
  simp only [comm_apply, sub_mul, mul_sub, mul_assoc]
  abel

private def nextOrder (V : Submodule k (Operator k)) : Submodule k (Operator k) :=
  ⨅ p : Polynomial k, V.comap (comm k p)

def orderLe : ℕ → Submodule k (Operator k)
  | 0 => nextOrder k ⊥
  | n + 1 => nextOrder k (orderLe n)

theorem order_zero (T : Operator k) :
    T ∈ orderLe k 0 ↔ ∀ p, comm k p T = 0 := by
  simp only [orderLe, nextOrder, Submodule.mem_iInf, Submodule.mem_comap, Submodule.mem_bot]

theorem order_succ (n : ℕ) (T : Operator k) :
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

theorem mult_order_zero (p : Polynomial k) : mult k p ∈ orderLe k 0 := by
  apply (order_zero k _).mpr
  intro q
  rw [comm_apply, ← map_mul, ← map_mul, mul_comm p q, sub_self]

/-- Commuting with the coordinate already forces polynomial multiplication. -/
theorem centralizer_X (T : Operator k) (h : comm k Polynomial.X T = 0) :
    T = mult k (T 1) := by
  have ht := sub_eq_zero.mp ((comm_apply k Polynomial.X T).symm.trans h)
  refine LinearMap.ext fun p => ?_
  rw [mult_apply]
  induction p using Polynomial.induction_on with
  | C c =>
    have hh := T.map_smul c (1 : Polynomial k)
    rw [Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm] at hh
    exact hh
  | add p q hp hq => rw [map_add, hp, hq, mul_add]
  | monomial n a ih =>
    have he : T (Polynomial.X * (Polynomial.C a * Polynomial.X ^ n)) =
        Polynomial.X * T (Polynomial.C a * Polynomial.X ^ n) :=
      LinearMap.congr_fun ht _
    rw [pow_succ', mul_left_comm (Polynomial.C a) Polynomial.X, he, ih, mul_left_comm Polynomial.X]

theorem order_zero_iff (T : Operator k) :
    T ∈ orderLe k 0 ↔ T = mult k (T 1) := by
  refine ⟨fun h => centralizer_X k T ((order_zero k T).mp h _), fun h => ?_⟩
  exact h.symm ▸ mult_order_zero k (T 1)

theorem order_mul {i j : ℕ} {S T : Operator k}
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

/-- Actual finite-order k-linear differential operators on k[X]. -/
def finiteOrder : Subalgebra k (Operator k) where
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

/-- The ordinary polynomial representation. -/
def ordinary : Weyl k →ₐ[k] Operator k :=
  representation (GLCAmitsurConnection.regular (Polynomial.derivative' (R := k)))

theorem ordinary_X : ordinary k (X k) = mult k Polynomial.X := representation_X _

theorem ordinary_D (p : Polynomial k) :
    ordinary k (D k) p = Polynomial.derivative p := by
  rw [ordinary, representation_D]
  rfl

theorem comm_D (p : Polynomial k) :
    comm k p (ordinary k (D k)) = mult k (Polynomial.derivative p) := by
  refine LinearMap.ext fun q => ?_
  rw [comm_apply, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    ordinary_D, ordinary_D, mult_apply, mult_apply, mult_apply, Polynomial.derivative_mul]
  abel

theorem D_order_one : ordinary k (D k) ∈ orderLe k 1 := by
  apply (order_succ k 0 _).mpr
  intro p
  rw [comm_D]
  exact mult_order_zero k _

theorem ordered_order (i j : ℕ) :
    ordinary k (ordered k (i,j)) ∈ orderLe k j := by
  have hx : ordinary k (X k ^ i) ∈ orderLe k 0 := by
    rw [map_pow, ordinary_X, ← map_pow]
    exact mult_order_zero k _
  have hd : ordinary k (D k ^ j) ∈ orderLe k j := by
    induction j with
    | zero =>
      rw [pow_zero, map_one, ← (mult k).map_one]
      exact mult_order_zero k _
    | succ j ih =>
      rw [pow_succ, map_mul]
      exact order_mul k ih (D_order_one k)
  change ordinary k (X k ^ i * D k ^ j) ∈ _
  rw [map_mul]
  simpa only [zero_add] using order_mul k hx hd

/-- PBW filtration by derivative order only, with no bound on the X degree. -/
def pbwLe (n : ℕ) : Submodule k (Weyl k) :=
  Submodule.span k {a | ∃ i j : ℕ, j ≤ n ∧ ordered k (i,j) = a}

theorem ordered_mem {n j : ℕ} (i : ℕ) (hj : j ≤ n) : ordered k (i,j) ∈ pbwLe k n :=
  Submodule.subset_span ⟨i, j, hj, rfl⟩

theorem ordinary_order {n : ℕ} {a : Weyl k} (h : a ∈ pbwLe k n) :
    ordinary k a ∈ orderLe k n := by
  have hl : pbwLe k n ≤ (orderLe k n).comap (ordinary k).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨i,j,hj,rfl⟩
    exact order_mono k hj (ordered_order k i j)
  exact hl h

theorem ordinary_mem (a : Weyl k) : ordinary k a ∈ finiteOrder k := by
  have hl : Submodule.span k (Set.range (ordered k)) ≤
      (finiteOrder k).toSubmodule.comap (ordinary k).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨i,j⟩,rfl⟩
    exact ⟨j, ordered_order k i j⟩
  rw [span_ordered] at hl
  exact hl Submodule.mem_top

def toFiniteOrder : Weyl k →ₐ[k] finiteOrder k :=
  (ordinary k).codRestrict (finiteOrder k) (ordinary_mem k)

end
end GLCPolynomialWeyl
