import GLCProjectiveInfChart

/-! The square uses actual multiplication by the chart and overlap units. Its sign comes from comparing transport from zero to infinity before and after a chart map. -/

open CategoryTheory
namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k

def Square (x y : Middle k) (a : Pairs k) : Prop :=
  (transition k y).val * extend (Cup.left k) (gauge k a).val =
  extend (Cup.right k) (gauge k a).val * (transition k x).val

theorem square_iff (x y : Middle k) (a : Pairs k) :
    Square k x y a ↔ sectionDifference k 0 a = x.1 - y.1 := by
  unfold Square transition gauge
  rw [extend_step _ (map_one (Cup.left k)), extend_step _ (map_one (Cup.right k))]
  change (step _ * step _).val = (step _ * step _).val ↔ _
  rw [Units.ext_iff.symm, ← step_add, ← step_add, step_injective.eq_iff,
    ← (overlapCoordinate k).injective.eq_iff, Cup.read_functions, map_sub]
  constructor <;> intro h <;> linear_combination h

theorem chart_iff (x y : Middle k) (a : Pairs k) :
    Intertwines (Cup.grad k) (forms k x) (forms k y) (gauge k a) ↔
      chartD k a = x.2 - y.2 := by
  unfold forms gauge
  rw [intertwines_iff _ (grad_add k) (Cup.grad_mul k) (grad_one k),
    ← Cup.read_grad, ← map_sub, (Cup.charts k).injective.eq_iff, eq_comm]

def atOrigin (a : Pairs k) : DualNumber k :=
  extend (fun p : P => p.1.eval 0) (gauge k a).val

theorem evaluate (a : Pairs k) :
    atOrigin k a = (step (Rigid.atZero k a)).val := by
  refine TrivSqZeroExt.ext (eval_one) ?_
  change (Cup.charts k a).1.eval 0 = (Cup.charts k a).1.coeff 0
  rw [coeff_zero_eq_eval_zero]

theorem fixed_iff (a : Pairs k) : atOrigin k a = 1 ↔ Rigid.atZero k a = 0 := by
  rw [evaluate]
  constructor
  · exact fun h => congrArg TrivSqZeroExt.snd h
  · intro h
    rw [h, step_zero]
    rfl

/-- Morphisms transport coefficients covariantly from x to y. The frame at zero is the
one in the supplied zero chart. A framed morphism must act identically there. -/
def Change (based : Bool) (x y : Middle k) (a : Pairs k) : Prop :=
  (Square k x y a ∧ Intertwines (Cup.grad k) (forms k x) (forms k y) (gauge k a)) ∧
  (based = true → atOrigin k a = 1)

def Boundary (based : Bool) (x y : Middle k) (a : Pairs k) : Prop :=
  dZero k a = x - y ∧ (based = true → Rigid.atZero k a = 0)

theorem change_iff (based : Bool) (x y : Middle k) (a : Pairs k) :
    Change k based x y a ↔ Boundary k based x y a := by
  unfold Change Boundary
  rw [square_iff, chart_iff, fixed_iff, Prod.ext_iff (x := dZero k a)]
  rfl

end
end GLC1.ProjectiveLine.InfLine
