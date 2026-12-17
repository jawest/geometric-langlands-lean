import GLCProjectiveCartierFreeTransition

/-! Reindex the infinity basis so a fixed Laurent residue specifies the
same mode on both charts. The coefficient is measured downstairs. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.PowerSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k

def weight (i : Fin p) : ℤ := if i.val = 0 then 0 else -1

def edgeDegree (z : ℤ) : Side.{u} → ℤ
  | .zero => 0
  | .infinity => z

def exponent (i : Fin p) := edgeDegree.{u} (weight p i)

private def flipIndex (i : Fin p) : Fin p :=
  if h : 0 < i.val then oppositeIndex p i h else i

omit [NeZero p] in
private theorem twice (i : Fin p) : flipIndex p (flipIndex p i) = i := by
  by_cases h : 0 < i.val
  · have ht : 0 < (oppositeIndex p i h).val := Nat.sub_pos_of_lt i.isLt
    rw [flipIndex, flipIndex, dif_pos h, dif_pos ht]
    exact Fin.ext (Nat.sub_sub_self i.isLt.le)
  · simp only [flipIndex, dif_neg h]

def perm : Equiv.Perm (Fin p) := ⟨flipIndex p, flipIndex p, twice p, twice p⟩

local notation "U" => upstairs k p 1

def basis : Side.{u} → Basis (Fin p) k[X] (U).chart.M
  | .zero => chartBasis k p
  | .infinity => (chartBasis k p).reindex (perm p)

def commonBasis : Basis (Fin p) L₀ (U).common.M := laurentBasis k p

private theorem negative (i : Fin p) (h : 0 < i.val) :
    (U).res Side.infinity (chartBasis k p (oppositeIndex p i h)) =
      (T (-1) : L₀) • commonBasis k p i := by
  have t := infinity_basis k p (oppositeIndex p i h) (Nat.sub_pos_of_lt i.isLt)
  rw [edge_num] at t
  have d : oppositeIndex p (oppositeIndex p i h) (Nat.sub_pos_of_lt i.isLt) = i :=
    Fin.ext (Nat.sub_sub_self i.isLt.le)
  rw [d] at t
  change Forms.chartRing k Side.infinity ((show k[X] from chartBasis k p _) * 1) =
    (show L₀ from (T (-1) : L₀) • laurentBasis k p i)
  rw [mul_one]
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L₀)).inv).1 t

theorem basis_res (s : Side.{u}) (i : Fin p) :
    (U).res s (basis k p s i) =
      (T (exponent p i s) : L₀) • commonBasis k p i := by
  cases s
  · rw [exponent, edgeDegree, LaurentPolynomial.T_zero, one_smul]
    have t := zero_basis k p i
    rw [edge_num] at t
    change Forms.chartRing k Side.zero ((show k[X] from chartBasis k p i) * 1) =
      (show L₀ from laurentBasis k p i)
    rw [mul_one]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L₀)).inv).1 t
  · rw [exponent, edgeDegree, weight]
    refine (congrArg ((U).res Side.infinity) ((chartBasis k p).reindex_apply (perm p) i)).trans ?_
    change (U).res Side.infinity (chartBasis k p (flipIndex p i)) = _
    by_cases h : i.val = 0
    · have hi : i = 0 := Fin.ext h
      subst i
      simp only [flipIndex, Fin.val_zero, lt_self_iff_false, dif_neg, not_false_eq_true,
        if_true, LaurentPolynomial.T_zero, one_smul]
      have t := infinity_unit k p
      rw [edge_num] at t
      change Forms.chartRing k Side.infinity ((show k[X] from chartBasis k p 0) * 1) =
        (show L₀ from laurentBasis k p 0)
      rw [mul_one]
      exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of L₀)).inv).1 t
    · rw [flipIndex, dif_pos (Nat.pos_of_ne_zero h), if_neg h]
      exact negative k p i _

end
end GLC1.ProjectiveLine.Cartier.PowerSum
