import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Matching polynomial sections on the two standard charts of the projective line

Use the orientation p(X) = X^z q(X⁻¹) on the Laurent overlap. This is
an explicit module of pairs, with no scheme or sheaf identification assumed.
-/

set_option warningAsError true

open Polynomial
open LaurentPolynomial (T invert invert_T mul_T_assoc)

namespace GLC1.ProjectiveLine

noncomputable section

variable (k : Type*) [Field k]

/-- Pairs of regular chart sections agreeing after inversion and the transition X^z. -/
def matching (z : ℤ) : Submodule k (k[X] × k[X]) where
  carrier := {s | toLaurentAlg s.1 = invert (toLaurentAlg s.2) * T z}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨p, q⟩ ⟨r, s⟩ hp hr
    change toLaurentAlg p = invert (toLaurentAlg q) * T z at hp
    change toLaurentAlg r = invert (toLaurentAlg s) * T z at hr
    change toLaurentAlg (p + r) = invert (toLaurentAlg (q + s)) * T z
    rw [map_add, map_add, map_add, add_mul, hp, hr]
  smul_mem' := by
    rintro a ⟨p, q⟩ hp
    change toLaurentAlg p = invert (toLaurentAlg q) * T z at hp
    change toLaurentAlg (a • p) = invert (toLaurentAlg (a • q)) * T z
    rw [map_smul, map_smul, map_smul, smul_mul_assoc, hp]

variable {k} {z : ℤ}

theorem mem_matching (p q : k[X]) :
    (p, q) ∈ matching k z ↔ p.toLaurent = invert q.toLaurent * T z := Iff.rfl

/-- On the first chart, mode i reads mode z − i on the second chart. -/
theorem matching_coeff {p q : k[X]} (h : (p, q) ∈ matching k z) (i : ℕ) :
    p.coeff i = (q.toLaurent : ℤ →₀ k) (z - i) := by
  have hp : (p.toLaurent : ℤ →₀ k) i = p.coeff i := by
    rw [toLaurent_apply, Finsupp.mapDomain_apply Nat.cast_injective, toFinsupp_apply]
  rw [← hp, (mem_matching p q).mp h]
  change (invert q.toLaurent * AddMonoidAlgebra.single z 1 : AddMonoidAlgebra k ℤ) (i : ℤ) = _
  rw [AddMonoidAlgebra.mul_single_apply, LaurentPolynomial.invert_apply, neg_sub, mul_one]

/-- A polynomial on the second chart has no negative modes. -/
theorem matching_bound {p q : k[X]} (h : (p, q) ∈ matching k z) (hp : p ≠ 0) :
    (p.natDegree : ℤ) ≤ z := by
  by_contra! hz
  apply leadingCoeff_ne_zero.mpr hp
  rw [leadingCoeff, matching_coeff h, toLaurent_apply]
  apply Finsupp.mapDomain_notin_range
  rintro ⟨i, hi⟩
  omega

/-- The first polynomial determines the second because inversion is an
automorphism and the transition monomial is a unit. -/
theorem matching_ext {s t : matching k z} (h : s.val.1 = t.val.1) : s = t := by
  apply Subtype.ext
  refine Prod.ext h ?_
  apply toLaurent_injective
  apply invert.injective
  apply (LaurentPolynomial.isUnit_T z).mul_left_inj.mp
  rw [← (mem_matching _ _).mp s.property, ← (mem_matching _ _).mp t.property, h]

/-- Reverse the coefficients and pad by the missing powers up to n. -/
theorem matching_reverse {n : ℕ} {p : k[X]} (hp : p.natDegree ≤ n) :
    (p, p.reverse * X ^ (n - p.natDegree)) ∈ matching k (n : ℤ) := by
  rw [mem_matching, map_mul, LaurentPolynomial.toLaurent_reverse, toLaurent_X_pow,
    mul_T_assoc, Nat.cast_sub hp, add_sub_cancel, map_mul, LaurentPolynomial.involutive_invert,
    invert_T, mul_T_assoc, neg_add_cancel, LaurentPolynomial.T_zero, mul_one]

variable (k)

/-- For nonnegative transition exponent, restriction to the first chart
identifies matching pairs with polynomials of degree at most n. -/
def matchingEquiv (n : ℕ) : matching k (n : ℤ) ≃ₗ[k] degreeLE k n where
  toFun s := ⟨s.val.1, by
    rw [mem_degreeLE, ← natDegree_le_iff_degree_le]
    by_cases h : s.val.1 = 0
    · simp [h]
    · exact_mod_cast matching_bound (p := s.val.1) (q := s.val.2) s.property h⟩
  invFun p := ⟨(p.val, p.val.reverse * X ^ (n - p.val.natDegree)),
    matching_reverse (natDegree_le_iff_degree_le.mpr (mem_degreeLE.mp p.property))⟩
  left_inv _ := matching_ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matchingEquiv_apply (n : ℕ) (s : matching k (n : ℤ)) :
    (matchingEquiv k n s).val = s.val.1 := rfl

theorem matchingEquiv_symm (n : ℕ) (p : degreeLE k n) :
    ((matchingEquiv k n).symm p).val =
      (p.val, p.val.reverse * X ^ (n - p.val.natDegree)) := rfl

theorem matching_finrank (n : ℕ) : Module.finrank k (matching k (n : ℤ)) = n + 1 := by
  rw [(matchingEquiv k n).finrank_eq, ← degreeLT_succ_eq_degreeLE,
    (degreeLTEquiv k (n + 1)).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- For every negative transition exponent the entire matching module vanishes. -/
theorem matching_negative (hz : z < 0) : matching k z = ⊥ := by
  apply eq_bot_iff.mpr
  rintro ⟨p, q⟩ h
  have hp : p = 0 := by
    by_contra hn
    have := matching_bound h hn
    omega
  exact congrArg Subtype.val (matching_ext (s := ⟨(p, q), h⟩) (t := (0 : matching k z)) hp)

end

end GLC1.ProjectiveLine
