import GLCProjectiveCartierSummandMaps
import Mathlib.LinearAlgebra.Basis.SMul

/-! In the dX and −dY frames the exponents are respectively i−1 and
p−i−1, using p−1 for residue zero on both charts. The overlap generator
of residue zero is X^p dX/X, in the zero-chart frame. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.FormSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "F₀" => upstairs k p 1
local notation "F₁" => upstairs k p X

def weight (i : Fin p) : ℤ := if i.val = 0 then -2 else -1

def index : Side.{u} → Fin p → Fin p
  | .zero, i => ⟨if i.val = 0 then p - 1 else i.val - 1, by split <;> omega⟩
  | .infinity, i => ⟨p - 1 - i.val, by omega⟩

omit [NeZero p] in
theorem index_injective (s : Side.{u}) : Function.Injective (index p s) := by
  intro a b h
  have e := congrArg Fin.val h
  apply Fin.ext
  cases s <;> simp only [index] at e
  · split_ifs at e <;> omega
  · omega

def permutation (s : Side.{u}) : Equiv.Perm (Fin p) :=
  Equiv.ofBijective (index p s) (Finite.injective_iff_bijective.mp (index_injective p s))

def basis (s : Side.{u}) : Basis (Fin p) k[X] (F₁).chart.M :=
  (chartBasis k p).reindex (permutation p s).symm

theorem basis_value (s : Side.{u}) (i : Fin p) :
    basis k p s i = (show (F₁).chart.M from (X : k[X]) ^ (index p s i).val) :=
  ((chartBasis k p).reindex_apply (permutation p s).symm i).trans (chartBasis_apply k p _)

private def shift (i : Fin p) : ℤ := if i.val = 0 then 1 else 0

def commonBasis : Basis (Fin p) L₀ (F₁).common.M :=
  (laurentBasis k p).unitsSMul (fun i => (LaurentPolynomial.isUnit_T (R := k) (shift p i)).unit)

theorem common_value (i : Fin p) :
    commonBasis k p i = (show (F₁).common.M from
      (T (if i.val = 0 then (p : ℤ) else (i.val : ℤ)) : L₀)) := by
  refine (Basis.unitsSMul_apply (v := laurentBasis k p)
    (w := fun r => (LaurentPolynomial.isUnit_T (R := k) (shift p r)).unit) i).trans ?_
  rw [laurentBasis_apply]
  change stretch k p (T (shift p i)) * T (i.val : ℤ) = T _
  rw [stretch_T, ← LaurentPolynomial.T_add, shift]
  split
  · rename_i h
    rw [h, Nat.cast_zero, add_zero, mul_one]
  · rw [mul_zero, zero_add]

theorem basis_res (s : Side.{u}) (i : Fin p) :
    (F₁).res s (basis k p s i) =
      (T (PowerSum.edgeDegree (weight p i) s) : L₀) • commonBasis k p i := by
  rw [basis_value, common_value]
  change Forms.chartRing k s ((X : k[X]) ^ (index p s i).val * X) =
    stretch k p (T (PowerSum.edgeDegree (weight p i) s)) *
      T (if i.val = 0 then (p : ℤ) else (i.val : ℤ))
  rw [← pow_succ, stretch_T, ← LaurentPolynomial.T_add]
  cases s
  · change toLaurent ((X : k[X]) ^ _) = T _
    rw [toLaurent_X_pow, PowerSum.edgeDegree, mul_zero, zero_add, index]
    congr 1
    split <;> dsimp only <;> omega
  · change LaurentPolynomial.invert (toLaurent ((X : k[X]) ^ _)) = T _
    rw [toLaurent_X_pow, LaurentPolynomial.invert_T, PowerSum.edgeDegree, weight, index]
    congr 1
    split <;> dsimp only <;> omega

end
end GLC1.ProjectiveLine.Cartier.FormSum
