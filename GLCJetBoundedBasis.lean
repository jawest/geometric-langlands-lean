import GLCJetDualProduct

/-! Bounded exponents and the signed principal-parts basis on the rational
polynomial line. The product defining a monomial includes the empty support. -/
namespace GLCJet.PolynomialLine.Action.Bounded
open PolyCoordinates MvPolynomial
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1800

local notation "J" => LocalChart.Jets ℚ B
local notation "L" => LocalChart.left ℚ B
local notation "P₁" => LocalChart.right ℚ B
local notation "E" => truncatedCoordinateEquiv ℚ (Fin 1)

abbrev Multi := Fin 1 →₀ ℕ
abbrev Index (n : ℕ) := {d : Multi // d.degree ≤ n}

theorem single_degree (d : Multi) : Finsupp.single 0 d.degree = d := by
  have h : Finsupp.single 0 (d 0) = d := by
    apply Finsupp.ext
    intro i
    rw [Subsingleton.elim i 0,Finsupp.single_eq_same]
  have t := congrArg Finsupp.degree h
  rw [Finsupp.degree_single] at t
  rwa [← t]

def index (n : ℕ) : Fin (n+1) ≃ Index n where
  toFun i := ⟨Finsupp.single 0 i.val, by rw [Finsupp.degree_single]; exact Nat.le_of_lt_succ i.isLt⟩
  invFun d := ⟨d.val.degree, Nat.lt_succ_of_le d.property⟩
  left_inv i := Fin.ext (Finsupp.degree_single _ _)
  right_inv d := Subtype.ext (single_degree d.val)

local instance indices (n : ℕ) : Fintype (Index n) :=
  Fintype.ofEquiv (Fin (n+1)) (index n)

def differenceMonomial (n : ℕ) (d : Multi) : J n :=
  d.prod fun i m => (P₁ n (X i) - L n (X i)) ^ m

theorem single_power (n i : ℕ) :
    differenceMonomial n (Finsupp.single 0 i) = jump n ^ i := by
  rw [differenceMonomial,Finsupp.prod_single_index (by simp)]
  rfl

theorem power (n : ℕ) (d : Multi) : differenceMonomial n d = jump n ^ d.degree := by
  exact (congrArg (differenceMonomial n) (single_degree d).symm).trans (single_power n _)

theorem above (n : ℕ) (d : Multi) (h : n < d.degree) : differenceMonomial n d = 0 := by
  rw [power]
  exact pow_eq_zero_of_le h (jump_nil n)

def monomialBasis (n : ℕ) : Basis (Index n) B (J n) := (Dual.basis n).reindex (index n)

theorem basis_apply (n : ℕ) (d : Index n) :
    monomialBasis n d = differenceMonomial n d.val := by
  rw [monomialBasis,Basis.reindex_apply,Dual.basis_apply,power]
  rfl

theorem basis_image (n : ℕ) (d : Index n) :
    E n (monomialBasis n d) = Ideal.Quotient.mk _ (monomial d.val 1) := by
  have e : E n (jump n) = Ideal.Quotient.mk _ (X (0 : Fin 1)) := by
    change E n (Ideal.Quotient.mk _ (upper ℚ (Fin 1) x) -
      Ideal.Quotient.mk _ (lower ℚ (Fin 1) x)) = _
    rw [← map_sub]
    exact truncatedCoordinate_signed ℚ (Fin 1) n 0
  rw [basis_apply,power,map_pow,e,← map_pow,X_pow_eq_monomial,single_degree]

theorem left_image (n : ℕ) (f : B) : E n (L n f) = Ideal.Quotient.mk _ (C f) :=
  congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_lower ℚ (Fin 1) f)

theorem right_image (n : ℕ) (f : B) :
    E n (P₁ n f) = Ideal.Quotient.mk _ (lawRight ℚ (Fin 1) f) :=
  congrArg (Ideal.Quotient.mk _) (diagonalCoordinate_upper ℚ (Fin 1) f)

theorem dual_eq (n : ℕ) (d : Index n) :
    (monomialBasis n).dualBasis d = (Dual.basis n).dualBasis ((index n).symm d) := by
  apply LinearMap.ext
  intro z
  rw [Basis.dualBasis_apply,Basis.dualBasis_apply,monomialBasis,Basis.repr_reindex_apply]

theorem left (n : ℕ) (d : Index n) (f : B) :
    (monomialBasis n).dualBasis d (L n f) = if d.val.degree = 0 then f else 0 := by
  rw [dual_eq,Dual.dual_apply]
  simpa only [pow_zero,one_smul,eq_comm] using read_term n ((index n).symm d) 0 f

theorem right (n : ℕ) (d : Index n) (f : B) :
    (monomialBasis n).dualBasis d (P₁ n f) = (Laws.Q d.val.degree).val f := by
  rw [dual_eq,Dual.dual_operator]
  rfl

theorem taylor (n : ℕ) (f : B) :
    ∑ d : Index n, (Laws.Q d.val.degree).val f • differenceMonomial n d.val = P₁ n f := by
  refine Eq.trans ?_ ((monomialBasis n).sum_repr (P₁ n f))
  apply Finset.sum_congr rfl
  intro d _
  rw [← Basis.dualBasis_apply,right,basis_apply]

end
end GLCJet.PolynomialLine.Action.Bounded
