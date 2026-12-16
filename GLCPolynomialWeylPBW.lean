import GLCPolynomialWeyl
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Ordered normal forms in the first Weyl algebra

The quotient relation makes the span of the ordered words stable under
left multiplication by both generators. To separate the words, act on
k[Y][X] with D = ∂/∂X + Y and evaluate at 1. This uses no factorial
division and works over any commutative coefficient ring.
-/

namespace GLCPolynomialWeyl
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [CommRing k]

/-- The first index is the coordinate degree and the second the operator order. -/
def ordered (p : ℕ × ℕ) : Weyl k := X k ^ p.1 * D k ^ p.2

theorem DX : D k * X k = X k * D k + 1 :=
  (sub_eq_iff_eq_add.mp (commutator k)).trans (add_comm _ _)

/-- Moving one derivative past a positive power of X. -/
theorem DX_pow (n : ℕ) :
    D k * X k ^ (n + 1) = X k ^ (n + 1) * D k + (n + 1) • X k ^ n := by
  induction n with
  | zero => simp [DX]
  | succ n ih =>
    rw [pow_succ' (X k) (n + 1), ← mul_assoc, DX, add_mul, one_mul, mul_assoc,
      ih, mul_add, ← mul_assoc, mul_smul_comm, ← pow_succ', add_assoc, ← pow_succ' (X k) n]
    simp only [succ_nsmul]

section Span
local notation "S" => Submodule.span k (Set.range (ordered k))

private theorem word_mem (i j : ℕ) : X k ^ i * D k ^ j ∈ S :=
  Submodule.subset_span ⟨(i, j), rfl⟩

private theorem mul_mem_of_words (a : Weyl k)
    (h : ∀ i j : ℕ, a * (X k ^ i * D k ^ j) ∈ S) (b : Weyl k) (hb : b ∈ S) :
    a * b ∈ S := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i,j⟩, rfl⟩ := hx
    exact h i j
  | zero => rw [mul_zero]; exact (S).zero_mem
  | add x y _ _ hx hy => rw [mul_add]; exact (S).add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact (S).smul_mem c hx

private theorem X_mul_mem : ∀ b : Weyl k, b ∈ S → X k * b ∈ S := by
  apply mul_mem_of_words
  intro i j
  rw [← mul_assoc, ← pow_succ']
  exact word_mem k _ _

private theorem D_mul_mem : ∀ b : Weyl k, b ∈ S → D k * b ∈ S := by
  apply mul_mem_of_words
  intro i j
  cases i with
  | zero =>
    rw [pow_zero, one_mul, ← pow_succ']
    simpa only [pow_zero, one_mul] using word_mem k 0 (j + 1)
  | succ i =>
    rw [← mul_assoc, DX_pow, add_mul, mul_assoc, ← pow_succ', smul_mul_assoc]
    exact (S).add_mem (word_mem k _ _) ((S).toAddSubmonoid.nsmul_mem (word_mem k i j) _)

/-- Spanning uses only the quotient relation and algebra generation. -/
theorem span_ordered : S = ⊤ := by
  have mul_mem (a : Weyl k) : ∀ b, b ∈ S → a * b ∈ S := by
    refine induction k (fun x => ∀ b, b ∈ S → x * b ∈ S) ?_ (X_mul_mem k)
      (D_mul_mem k) ?_ ?_ a
    · intro c b hb
      rw [← Algebra.smul_def]
      exact (S).smul_mem c hb
    · intro x y hx hy b hb
      rw [mul_assoc]
      exact hx _ (hy _ hb)
    · intro x y hx hy b hb
      rw [add_mul]
      exact (S).add_mem (hx _ hb) (hy _ hb)
  refine top_unique fun a _ => ?_
  have hone : (1 : Weyl k) ∈ S := by simpa using word_mem k 0 0
  simpa only [mul_one] using mul_mem a 1 hone

end Span

/-- A low-order normal ordering calculation with both correction terms. -/
theorem D_sq_X_sq :
    D k ^ 2 * X k ^ 2 = X k ^ 2 * D k ^ 2 + 4 * X k * D k + 2 := by
  have h : D k * X k ^ 2 = X k ^ 2 * D k + 2 * X k := by
    simpa only [Nat.reduceAdd, pow_one, two_smul, two_mul] using DX_pow k 1
  calc
    _ = D k * (X k ^ 2 * D k + 2 * X k) := by rw [← h, pow_two (D k), mul_assoc]
    _ = (X k ^ 2 * D k + 2 * X k) * D k + 2 * (X k * D k + 1) := by
      rw [mul_add, ← mul_assoc, h, ← DX]
      noncomm_ring
    _ = _ := by noncomm_ring; norm_num

section Auxiliary
/-- Polynomials in X with coefficients in the independent parameter Y. -/
abbrev Space := Polynomial (Polynomial k)

local notation "x" => (Polynomial.X : Space k)
local notation "y" => (Polynomial.X : Polynomial k)

private def shift : Module.End k (Space k) :=
  (LinearMap.mulLeft (Polynomial k) x).restrictScalars k

private def raising : Module.End k (Space k) :=
  (Polynomial.derivative + LinearMap.mulLeft (Polynomial k) (Polynomial.C y)).restrictScalars k

private theorem auxiliary_relation :
    raising k * shift k - shift k * raising k = 1 := by
  refine LinearMap.ext fun p => ?_
  change Polynomial.derivative (x * p) + Polynomial.C y * (x * p) -
    x * (Polynomial.derivative p + Polynomial.C y * p) = p
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, mul_add,
    mul_left_comm (Polynomial.C y), add_assoc, add_sub_cancel_right]

/-- A representation with a free auxiliary parameter. -/
def auxiliary : Weyl k →ₐ[k] Module.End k (Space k) :=
  lift k (shift k) (raising k) (auxiliary_relation k)

private theorem aux_X (p : Space k) : auxiliary k (X k) p = x * p := by
  rw [auxiliary, lift_X]
  rfl

private theorem aux_D (p : Space k) :
    auxiliary k (D k) p = Polynomial.derivative p + Polynomial.C y * p := by
  rw [auxiliary, lift_D]
  rfl

private theorem aux_X_pow (i : ℕ) (p : Space k) :
    auxiliary k (X k ^ i) p = x ^ i * p := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, aux_X, ih, pow_succ', mul_assoc]

private theorem aux_D_pow (j : ℕ) :
    auxiliary k (D k ^ j) 1 = Polynomial.C (y ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, aux_D, ih, Polynomial.derivative_C, zero_add,
      ← map_mul, ← pow_succ']

/-- Evaluate an operator on the constant 1 in the auxiliary representation. -/
def symbol : Weyl k →ₗ[k] Space k where
  toFun a := auxiliary k a 1
  map_add' a b := by rw [map_add, LinearMap.add_apply]
  map_smul' c a := by rw [map_smul, LinearMap.smul_apply]; rfl

theorem symbol_ordered (i j : ℕ) :
    symbol k (ordered k (i, j)) = Polynomial.C (y ^ j) * x ^ i := by
  change auxiliary k (X k ^ i * D k ^ j) 1 = _
  rw [map_mul, Module.End.mul_apply, aux_X_pow, aux_D_pow, mul_comm]

/-- Read off the coefficient with coordinate degree i and operator order j. -/
def coefficient (p : ℕ × ℕ) : Weyl k →ₗ[k] k where
  toFun a := ((symbol k a).coeff p.1).coeff p.2
  map_add' a b := by simp only [map_add, Polynomial.coeff_add]
  map_smul' c a := by simp only [map_smul, Polynomial.coeff_smul, RingHom.id_apply]

theorem coefficient_ordered (p q : ℕ × ℕ) :
    coefficient k p (ordered k q) = if q = p then 1 else 0 := by
  obtain ⟨i,j⟩ := p
  obtain ⟨a,b⟩ := q
  change ((symbol k (ordered k (a,b))).coeff i).coeff j = _
  rw [symbol_ordered, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i = a
  · subst a
    simp [Polynomial.coeff_X_pow, eq_comm]
  · simp [hi, Ne.symm hi]

end Auxiliary

/-- The two coefficient extractions split the family of ordered words. -/
theorem ordered_independent : LinearIndependent k (ordered k) := by
  rw [linearIndependent_iff']
  intro s f hf p hp
  have h := congrArg (coefficient k p) hf
  simp only [map_sum, map_smul, coefficient_ordered, smul_eq_mul, map_zero] at h
  simpa [mul_ite, hp] using h

/-- PBW basis of the presented algebra over its coefficient ring. -/
def pbwBasis : Basis (ℕ × ℕ) k (Weyl k) :=
  Basis.mk (ordered_independent k) (span_ordered k).ge

theorem pbwBasis_apply (p : ℕ × ℕ) : pbwBasis k p = ordered k p :=
  Basis.mk_apply _ _ _

/-- The explicit coefficient functional computes the basis coordinate. -/
theorem coefficient_eq_coord (p : ℕ × ℕ) :
    coefficient k p = (pbwBasis k).coord p := by
  apply (pbwBasis k).ext
  intro q
  rw [Basis.coord_apply, Basis.repr_self_apply, pbwBasis_apply, coefficient_ordered]

theorem normalForm (a : Weyl k) :
    ∃! c : (ℕ × ℕ) →₀ k, Finsupp.linearCombination k (ordered k) c = a := by
  have hb : ⇑(pbwBasis k) = ordered k := funext (pbwBasis_apply k)
  rw [← hb]
  refine ⟨(pbwBasis k).repr a, (pbwBasis k).linearCombination_repr a, ?_⟩
  intro c hc
  rw [← hc, Basis.repr_linearCombination]

/-- Evaluation at 1 already detects an element in this representation. -/
theorem symbol_injective : Function.Injective (symbol k) := by
  intro a b h
  apply (pbwBasis k).ext_elem_iff.mpr
  intro p
  change (pbwBasis k).coord p a = (pbwBasis k).coord p b
  rw [← coefficient_eq_coord]
  exact congrArg (fun z : Space k => (z.coeff p.1).coeff p.2) h

theorem auxiliary_injective : Function.Injective (auxiliary k) :=
  fun _ _ h => symbol_injective k (LinearMap.congr_fun h 1)

/-- In ascending derivative order the correction coefficients are 2 and 4. -/
theorem normal_D_sq_X_sq :
    (pbwBasis k).repr (D k ^ 2 * X k ^ 2) =
      Finsupp.single (2,2) 1 + Finsupp.single (1,1) 4 + Finsupp.single (0,0) 2 := by
  apply (pbwBasis k).repr.symm.injective
  rw [LinearEquiv.symm_apply_apply, map_add, map_add,
    Basis.repr_symm_single, Basis.repr_symm_single,
    Basis.repr_symm_single, pbwBasis_apply, pbwBasis_apply, pbwBasis_apply]
  simp only [ordered, pow_zero, pow_one, one_mul, one_smul, Algebra.smul_def,
    map_ofNat, map_one, mul_one, D_sq_X_sq, mul_assoc]

end
end GLCPolynomialWeyl
