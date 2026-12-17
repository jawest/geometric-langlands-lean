import GLCTorusRepresentatives
import GLCAlexanderWhitney

/-! # Signed Alexander–Whitney product on canonical representatives

Cut in simplicial degree m and commute differential form degree m
past the second simplicial degree n. This checks multiplication on
the specified representatives, without a choice of arbitrary lifts.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCTorusTotal
noncomputable section
universe u
open GLCTorusFrame GLCTorusAtlas
variable (k : Type u) [Field k] {n p q : ℕ}

open SimplexCategory GLCFoundations
variable {m : ℕ}

def firstCut (m n : ℕ) : ⦋m⦌ ⟶ ⦋m+n⦌ :=
  AlexanderWhitney.front (show m+n = m+n from rfl)

def lastCut (m n : ℕ) : ⦋n⦌ ⟶ ⦋m+n⦌ :=
  AlexanderWhitney.back (show m+n = m+n from rfl)

theorem first_basis (i : Fin m) (n : ℕ) :
    cotangent k (weights (firstCut m n)) (Pi.basisFun k (Fin m) i) =
      Pi.basisFun k (Fin (m+n)) (Fin.castAdd n i) := by
  have h : weights (firstCut m n) (axis i) = axis (Fin.castAdd n i) := by
    rw [weights_axis]
    funext j
    change (if j.val < i.val+1 then (1 : ℤ) else 0) -
      (if j.val < i.val then 1 else 0) = axis (Fin.castAdd n i) j
    simp only [axis, Pi.single_apply, Fin.ext_iff, show (Fin.castAdd n i).val = i.val from rfl]
    split_ifs <;> omega
  rw [← symbol_axis, cotangent_symbol, h, symbol_axis]
  rfl

theorem last_basis (m : ℕ) (i : Fin n) :
    cotangent k (weights (lastCut m n)) (Pi.basisFun k (Fin n) i) =
      Pi.basisFun k (Fin (m+n)) (Fin.natAdd m i) := by
  have h : weights (lastCut m n) (axis i) = axis (Fin.natAdd m i) := by
    rw [weights_axis]
    funext j
    change (if j.val < i.val+1+m then (1 : ℤ) else 0) -
      (if j.val < i.val+m then 1 else 0) = axis (Fin.natAdd m i) j
    simp only [axis, Pi.single_apply, Fin.ext_iff, show (Fin.natAdd m i).val = m+i.val from rfl]
    split_ifs <;> omega
  rw [← symbol_axis, cotangent_symbol, h, symbol_axis]
  rfl

theorem top_wedge (m n : ℕ) :
    wedgePull k (weights (firstCut m n)) (top k m).val *
      wedgePull k (weights (lastCut m n)) (top k n).val = (top k (m+n)).val := by
  change ExteriorAlgebra.map (cotangent k (weights (firstCut m n)))
      (ExteriorAlgebra.ιMulti k m (Pi.basisFun k (Fin m))) *
    ExteriorAlgebra.map (cotangent k (weights (lastCut m n)))
      (ExteriorAlgebra.ιMulti k n (Pi.basisFun k (Fin n))) =
        ExteriorAlgebra.ιMulti k (m+n) (Pi.basisFun k (Fin (m+n)))
  erw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  simp only [ExteriorAlgebra.ιMulti_apply,
    Function.comp_apply, first_basis, last_basis]
  rw [List.ofFn_add (m := m) (n := n), List.prod_append]
  rfl

theorem pull_scalar (f : W m →+ W n) (a : k) (x : Actual k m) :
    actualPull k f (a • x) = a • actualPull k f x :=
  (actualPull k f).toLinearMap.map_smul _ _

theorem cup_AW [CharZero k] (x : H k m) (y : H k n) :
    diagonalRep k (cup k x y) = (-1:k)^(m*n) •
      (actualPull k (weights (firstCut m n)) (diagonalRep k x) *
        actualPull k (weights (lastCut m n)) (diagonalRep k y)) := by
  rw [diagonal_formula, diagonal_formula, diagonal_formula, cup, LinearEquiv.apply_symm_apply,
    pull_scalar, pull_scalar, actualPull_fixed, actualPull_fixed, smul_mul_assoc,
    mul_smul_comm, ← map_mul]
  erw [top_wedge k m n, smul_smul, smul_smul, mul_assoc]

end
end GLCTorusTotal
