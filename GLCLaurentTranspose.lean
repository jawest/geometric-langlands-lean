import GLCLaurentInversion

/-!
# Formal transpose on Laurent differential operators

The residue pairing reads the coefficient of X⁻¹. Integration by parts
and the Laurent normal form give existence at each order in characteristic
zero. Uniqueness uses only the individual Laurent modes.
-/

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open LaurentPolynomial (T T_add)
variable (k : Type u) [CommRing k]
local notation "L" => LaurentPolynomial k

theorem deriv_T (z : ℤ) : deriv k (T z) = z • (T (z-1) : L) := by
  have step (i : ℤ) : deriv k (T (i+1)) = (i+1) • (T (i+1-1) : L) ↔
      deriv k (T i) = i • (T (i-1) : L) := by
    rw [add_sub_cancel_right, T_add, Derivation.leibniz, deriv_X, smul_eq_mul, mul_one,
      smul_eq_mul, add_smul, one_smul, add_comm, add_left_inj]
    have he : T 1 * (i • (T (i-1) : L)) = i • (T i : L) := by
      rw [mul_smul_comm, ← T_add, add_sub_cancel]
    rw [← he, (LaurentPolynomial.isUnit_T 1).mul_right_inj]
  refine Int.induction_on z ?_ (fun i ih => (step i).mpr ih) ?_
  · rw [LaurentPolynomial.T_zero, Derivation.map_one_eq_zero, zero_smul]
  · intro i ih
    exact (step (-(i : ℤ) - 1)).mp (by rw [sub_add_cancel]; exact ih)

def resPair (f g : L) : k := (f * g) (-1)

theorem resPair_symm (f g : L) : resPair k f g = resPair k g f := by
  rw [resPair, mul_comm, resPair]

theorem resPair_T (f : L) (j : ℤ) : resPair k f (T j) = f (-1-j) := by
  change (f * AddMonoidAlgebra.single j 1 : AddMonoidAlgebra k ℤ) (-1) = _
  rw [AddMonoidAlgebra.mul_single_apply, mul_one]

theorem resPair_ext {f g : L} (h : ∀ x, resPair k f x = resPair k g x) : f = g := by
  apply Finsupp.ext
  intro j
  simpa only [resPair_T, sub_sub_cancel] using h (T (-1-j))

theorem residue_deriv (f : L) : deriv k f (-1) = 0 := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, add_zero]
  | C_mul_T j a =>
    rw [← LaurentPolynomial.smul_eq_C_mul, Derivation.map_smul, deriv_T]
    by_cases hj : j = 0
    · rw [hj, zero_smul, smul_zero, Finsupp.zero_apply]
    · rw [Finsupp.smul_apply, Finsupp.smul_apply, LaurentPolynomial.T_apply,
        if_neg (by omega), smul_zero, smul_zero]

def Adjoint (F G : Op k) : Prop := ∀ f g, resPair k (F f) g = resPair k f (G g)

theorem adjoint_unique {F G H : Op k} (h : Adjoint k F G) (h' : Adjoint k F H) : G = H := by
  refine LinearMap.ext fun g => resPair_ext k fun f => ?_
  rw [resPair_symm, ← h, h', resPair_symm]

theorem adjoint_symm {F G : Op k} (h : Adjoint k F G) : Adjoint k G F := by
  intro f g
  rw [resPair_symm, ← h, resPair_symm]

theorem adjoint_mult (p : L) : Adjoint k (mult k p) (mult k p) := by
  intro f g
  rw [resPair, resPair, mult_apply, mult_apply, mul_comm p f, mul_assoc]

theorem adjoint_deriv : Adjoint k (deriv k).toLinearMap (-(deriv k).toLinearMap) := by
  intro f g
  have h := residue_deriv k (f*g)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm g, Finsupp.add_apply,
    add_comm] at h
  rw [resPair, resPair, LinearMap.neg_apply, mul_neg, Finsupp.neg_apply]
  exact eq_neg_of_add_eq_zero_left h

theorem adjoint_add {F G A B : Op k} (h : Adjoint k F G) (h' : Adjoint k A B) :
    Adjoint k (F + A) (G + B) := by
  intro f g
  simp only [resPair, LinearMap.add_apply, add_mul, mul_add, Finsupp.add_apply]
  exact congrArg₂ (· + ·) (h f g) (h' f g)

theorem adjoint_mul {F G A B : Op k} (h : Adjoint k F G) (h' : Adjoint k A B) :
    Adjoint k (F * A) (B * G) := by
  intro f g
  rw [Module.End.mul_apply, Module.End.mul_apply, h, h']

theorem adjoint_term (j : ℕ) (p : L) :
    ∃ G ∈ orderLe k j, Adjoint k (term k j p) G := by
  induction j with
  | zero => rw [term_zero]; exact ⟨_,mult_order_zero k p,adjoint_mult k p⟩
  | succ j ih =>
    obtain ⟨G,hG,ha⟩ := ih
    rw [term, pow_succ, ← mul_assoc]
    refine ⟨-((deriv k).toLinearMap) * G, ?_, adjoint_mul k ha (adjoint_deriv k)⟩
    rw [add_comm]
    exact order_mul k ((orderLe k 1).neg_mem (order_deriv k)) hG

theorem adjoint_expansion (n : ℕ) (a : ℕ → L) :
    ∃ G ∈ orderLe k n, Adjoint k (expansion k n a) G := by
  induction n with
  | zero =>
    rw [expansion, Finset.range_one, Finset.sum_singleton]
    exact adjoint_term k 0 _
  | succ n ih =>
    obtain ⟨F,hF,h⟩ := ih
    obtain ⟨G,hG,h'⟩ := adjoint_term k (n+1) (a (n+1))
    rw [expansion, Finset.sum_range_succ]
    exact ⟨_, (orderLe k _).add_mem (order_mono k (Nat.le_succ n) hF) hG,
      adjoint_add k h h'⟩

end
end GLCLaurent

namespace GLCLaurent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

variable (k : Type u) [Field k] [CharZero k]

theorem adjoint_exists_of_order {n : ℕ} {F : Op k} (h : F ∈ orderLe k n) :
    ∃ G ∈ orderLe k n, Adjoint k F G := by
  obtain ⟨a,rfl⟩ := (order_iff_expansion k n F).mp h
  exact adjoint_expansion k n a

theorem adjoint_exists (F : finiteOrder k) :
    ∃ G : finiteOrder k, Adjoint k F.val G.val := by
  obtain ⟨n,hn⟩ := F.property
  obtain ⟨G,hG,h⟩ := adjoint_exists_of_order k hn
  exact ⟨⟨G,n,hG⟩,h⟩

/-- Formal transpose relative to the Laurent coefficient pairing. -/
def formalTranspose (F : finiteOrder k) : finiteOrder k := (adjoint_exists k F).choose

theorem formalTranspose_spec (F : finiteOrder k) :
    Adjoint k F.val (formalTranspose k F).val := (adjoint_exists k F).choose_spec

theorem formalTranspose_twice (F : finiteOrder k) :
    formalTranspose k (formalTranspose k F) = F :=
  Subtype.ext (adjoint_unique k (formalTranspose_spec k _) (adjoint_symm k (formalTranspose_spec k F)))

theorem formalTranspose_order (F : finiteOrder k) (n : ℕ) :
    (formalTranspose k F).val ∈ orderLe k n ↔ F.val ∈ orderLe k n := by
  have aux (A : finiteOrder k) (h : A.val ∈ orderLe k n) :
      (formalTranspose k A).val ∈ orderLe k n := by
    obtain ⟨G,hG,ha⟩ := adjoint_exists_of_order k h
    rw [adjoint_unique k (formalTranspose_spec k _) ha]
    exact hG
  exact ⟨fun h => formalTranspose_twice k F ▸ aux _ h, aux F⟩

theorem formalTranspose_mul (F G : finiteOrder k) :
    formalTranspose k (F * G) = formalTranspose k G * formalTranspose k F :=
  Subtype.ext (adjoint_unique k (formalTranspose_spec k _)
    (adjoint_mul k (formalTranspose_spec k F) (formalTranspose_spec k G)))

def transposeEquiv : finiteOrder k ≃ₗ[k] finiteOrder k where
  toFun := formalTranspose k
  invFun := formalTranspose k
  left_inv := formalTranspose_twice k
  right_inv := formalTranspose_twice k
  map_add' F G := Subtype.ext (adjoint_unique k (formalTranspose_spec k _)
    (adjoint_add k (formalTranspose_spec k F) (formalTranspose_spec k G)))
  map_smul' a F := by
    apply Subtype.ext
    apply adjoint_unique k (formalTranspose_spec k (a • F))
    intro f g
    change resPair k (a • F.val f) g = resPair k f (a • (formalTranspose k F).val g)
    rw [resPair, resPair, smul_mul_assoc, mul_smul_comm, Finsupp.smul_apply,
      Finsupp.smul_apply]
    exact congrArg (a • ·) (formalTranspose_spec k F f g)

end
end GLCLaurent
