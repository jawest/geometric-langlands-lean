import GLCProjectiveCartierFormSumBasis

/-! On the signed frames dX, −dY the derivatives have opposite signs.
In characteristic p the two coefficients i and −(p−i) agree. -/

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
open KaehlerDifferential

theorem signed_chart (s : Side.{u}) (f : k[X]) :
    affineD k s f = match s with
      | .zero => derivative f
      | .infinity => -derivative f := by
  change Forms.frame k s (D k k[X] f) = _
  cases s
  · exact polynomialEquiv_D _ _
  · exact congrArg Neg.neg (polynomialEquiv_D _ _)

theorem function_zero (i : Fin p) :
    PowerSum.basis k p Side.zero i = (show (F₀).chart.M from (X : k[X]) ^ i.val) :=
  chartBasis_apply _ _ _

theorem function_infinity (i : Fin p) :
    PowerSum.basis k p Side.infinity i =
      (show (F₀).chart.M from (X : k[X]) ^ (if i.val = 0 then 0 else p - i.val)) := by
  refine ((chartBasis k p).reindex_apply (PowerSum.perm p) i).trans
    ((chartBasis_apply _ _ _).trans ?_)
  change (X : k[X]) ^ (if h : 0 < i.val then oppositeIndex p i h else i).val = _
  by_cases h : 0 < i.val
  · rw [dif_pos h, if_neg h.ne']
    rfl
  · have e : i.val = 0 := by omega
    rw [dif_neg h, if_pos e, e]

variable [CharP k p]

theorem derivative_basis (s : Side.{u}) (i : Fin p) :
    (differential k p).poly s (PowerSum.basis k p s i) = i.val • basis k p s i := by
  rw [basis_value]
  cases s
  · rw [function_zero]
    change affineD k Side.zero ((X : k[X]) ^ i.val) =
      i.val • ((X : k[X]) ^ (index p Side.zero i).val)
    rw [signed_chart, derivative_X_pow, nsmul_eq_mul, map_natCast, index]
    by_cases h : i.val = 0
    · simp [h]
    · simp only [if_neg h]
  · rw [function_infinity]
    change affineD k Side.infinity ((X : k[X]) ^ (if i.val = 0 then 0 else p - i.val)) =
      i.val • ((X : k[X]) ^ (index p Side.infinity i).val)
    rw [signed_chart, derivative_X_pow, nsmul_eq_mul, map_natCast, index]
    by_cases h : i.val = 0
    · simp [h]
    · have hp : (p : k[X]) = 0 := by
        rw [← map_natCast (C : k →+* k[X]), CharP.cast_eq_zero k p, map_zero]
      rw [if_neg h, Nat.cast_sub i.isLt.le, hp, zero_sub, neg_mul, neg_neg,
        show p - i.val - 1 = p - 1 - i.val by omega]

theorem derivative_column (s : Side.{u}) (i : Fin p) (x : k[X]) :
    (differential k p).poly s (x • PowerSum.basis k p s i) =
      i.val • (x • basis k p s i) := by
  rw [map_smul, derivative_basis, smul_comm]

end
end GLC1.ProjectiveLine.Cartier.FormSum
