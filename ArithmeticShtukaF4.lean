import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FinCases

/-!
# A row that detects failure of numerical Frobenius invariance

The classical coordinate example in SHTUKAS-OVER-SPEC-Z.md, item 6
(Definition 5.3). Only the row is twisted. The line stays fixed.
This finite-field calculation does not construct an arithmetic shtuka
or prove the descent criterion of Proposition 5.4.
-/

set_option warningAsError true

namespace ArithmeticShtuka.F4

open Polynomial
noncomputable section

def modulus : (ZMod 2)[X] := X ^ 2 + X + 1

theorem modulus_degree : modulus.natDegree = 2 := by
  simpa [modulus] using natDegree_quadratic (b := (1 : ZMod 2)) (c := 1) one_ne_zero

instance modulus_irreducible : Fact (Irreducible modulus) := by
  constructor
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [modulus_degree]
    decide
  · intro x
    rw [IsRoot.def]
    simp only [modulus, eval_add, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide

/-- The field obtained by adjoining a root of X² + X + 1 over 𝔽₂. -/
abbrev K := AdjoinRoot modulus

instance charTwo : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) K 2

theorem card_K : Nat.card K = 4 := by
  have hn : modulus ≠ 0 := modulus_irreducible.out.ne_zero
  rw [Nat.card_congr (AdjoinRoot.powerBasis hn).basis.equivFun.toEquiv,
    Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card,
    Fintype.card_fin, AdjoinRoot.powerBasis_dim, modulus_degree]
  rfl

def θ : K := AdjoinRoot.root modulus

theorem theta_relation : θ ^ 2 + θ + 1 = 0 := by
  have h := AdjoinRoot.mk_self (f := modulus)
  change AdjoinRoot.mk modulus (X ^ 2 + X + 1) = 0 at h
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_one] at h
  exact h

def v : Fin 2 → K := ![1, θ]
def line : Submodule K (Fin 2 → K) := Submodule.span K {v}
def row : Matrix (Fin 1) (Fin 2) K := !![θ, 1]

theorem line_dim : Module.finrank K line = 1 := by
  unfold line
  apply finrank_span_singleton
  intro h
  exact one_ne_zero (congrFun h 0 : (1 : K) = 0)

theorem row_apply : row.toLin' v = 0 := by
  funext i
  fin_cases i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, row, v,
    CharTwo.add_self_eq_zero]

theorem twist_row : row.map (frobenius K 2) = !![θ ^ 2, 1] := by
  ext i j
  fin_cases i
  fin_cases j <;> simp [row, frobenius_def]

theorem twist_apply : (row.map (frobenius K 2)).toLin' v = ![1] := by
  have h : θ ^ 2 + θ = 1 := by
    rw [eq_neg_of_add_eq_zero_left theta_relation, CharTwo.neg_eq]
  rw [twist_row]
  funext i
  fin_cases i
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, h]

/-- Image dimensions on the same line, for the original row and its entrywise square. -/
theorem image_dimensions :
    Module.finrank K (line.map row.toLin') = 0 ∧
    Module.finrank K (line.map (row.map (frobenius K 2)).toLin') = 1 := by
  unfold line
  rw [Submodule.map_span, Set.image_singleton, row_apply, Submodule.span_zero_singleton,
    finrank_bot, Submodule.map_span, Set.image_singleton, twist_apply]
  refine ⟨rfl, finrank_span_singleton ?_⟩
  intro h
  exact one_ne_zero (congrFun h 0 : (1 : K) = 0)

/-- Entrywise squaring of the row changes the dimension of its image on this line. -/
theorem not_invariant :
    Module.finrank K (line.map row.toLin') ≠
      Module.finrank K (line.map (row.map (frobenius K 2)).toLin') := by
  rw [image_dimensions.1, image_dimensions.2]
  exact zero_ne_one

end

end ArithmeticShtuka.F4
