import GLCProjectiveInfDual
import GLCProjectiveCupFrames

/-! Each line comes with trivializations lifting the given special-fibre bases. The transition transports the zero-chart coefficient to infinity. Forms are in the dX and −dY frames. -/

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

def transition (x : Middle k) : (DualNumber L)ˣ :=
  step (overlapCoordinate k x.1)

def forms (x : Middle k) : DualNumber P :=
  tiny (Cup.charts k x.2)

def gauge (a : Pairs k) : (DualNumber P)ˣ :=
  step (Cup.charts k a)

theorem all_data (t : (DualNumber L)ˣ) (A : DualNumber P)
    (ht : t.val.fst = 1) (hA : A.fst = 0) :
    ∃! x : Middle k, transition k x = t ∧ forms k x = A := by
  refine ⟨((overlapCoordinate k).symm t.val.snd, (Cup.charts k).symm A.snd), ?_, ?_⟩
  · simp only [transition, forms, LinearEquiv.apply_symm_apply, step_all t ht, tiny_all A hA,
      and_self]
  · rintro x ⟨h, g⟩
    exact Prod.ext ((overlapCoordinate k).eq_symm_apply.mpr (congrArg (fun u => u.val.snd) h))
      ((Cup.charts k).eq_symm_apply.mpr (congrArg TrivSqZeroExt.snd g))

theorem all_gauges (u : (DualNumber P)ˣ) (h : u.val.fst = 1) :
    ∃! a : Pairs k, gauge k a = u := by
  refine ⟨(Cup.charts k).symm u.val.snd, ?_, fun _ e =>
    (Cup.charts k).eq_symm_apply.mpr (congrArg (fun t => t.val.snd) e)⟩
  change gauge k ((Cup.charts k).symm u.val.snd) = u
  rw [gauge, LinearEquiv.apply_symm_apply, step_all u h]

def leftForm (A : DualNumber P) : DualNumber L := extend (Cup.left k) A
def rightForm (A : DualNumber P) : DualNumber L :=
  extend (fun p => Cup.right k p * T (-2)) A

def Compatible (x : Middle k) : Prop :=
  Intertwines (Cup.deriv k) (leftForm k (forms k x)) (rightForm k (forms k x))
    (transition k x)

theorem compatible_iff (x : Middle k) : Compatible k x ↔ dOne k x = 0 := by
  unfold Compatible leftForm rightForm forms transition
  rw [extend_tiny _ (map_zero (Cup.left k)),
    extend_tiny _ (show Cup.right k 0 * T (-2) = 0 by rw [map_zero, zero_mul]),
    intertwines_iff _ (map_add (Cup.deriv k)) (Cup.deriv_mul k) (Derivation.map_one_eq_zero _)]
  rw [← Cup.read_forms, ← Cup.read_deriv, ← sub_eq_zero, ← map_sub,
    map_eq_zero_iff _ (overlapCoordinate k).injective]
  rfl

theorem grad_add (a b : P) : Cup.grad k (a+b) = Cup.grad k a + Cup.grad k b :=
  Prod.ext (map_add (RegularDR.chartDer k Side.zero) _ _)
    (map_add (RegularDR.chartDer k Side.infinity) _ _)

theorem grad_one : Cup.grad k 1 = 0 :=
  Prod.ext (Derivation.map_one_eq_zero (RegularDR.chartDer k Side.zero))
    (Derivation.map_one_eq_zero (RegularDR.chartDer k Side.infinity))

theorem chart_connection (x : Middle k) (s t : DualNumber P) :
    connection (Cup.grad k) (forms k x) (s*t) =
    s * connection (Cup.grad k) (forms k x) t + t * extend (Cup.grad k) s :=
  connection_rule _ (grad_add k) (Cup.grad_mul k) _ _ _

end
end GLC1.ProjectiveLine.InfLine
