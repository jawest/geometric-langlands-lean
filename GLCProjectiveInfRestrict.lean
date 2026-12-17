import GLCProjectiveInfChart

/-! The two overlap operators are restrictions of the chart connections. A pair of matching sections therefore has matching covariant derivatives. -/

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

theorem connection_res (f : P →ₐ[k] L) (w : P → L)
    (hw : ∀ a b, w (a+b) = w a + w b) (hm : ∀ a b, w (a*b) = w a * f b)
    (hd : ∀ a, Cup.deriv k (f a) = w (Cup.grad k a)) (A s : DualNumber P) :
    extend w (connection (Cup.grad k) A s) =
      connection (Cup.deriv k) (extend w A) (extend f s) := by
  refine TrivSqZeroExt.ext ?_ ?_
  · change w (Cup.grad k s.fst + A.fst*s.fst) =
      Cup.deriv k (f s.fst) + w A.fst * f s.fst
    rw [hw, hm, hd]
  · change w (Cup.grad k s.snd + (A.fst*s.snd + A.snd*s.fst)) =
      Cup.deriv k (f s.snd) + (w A.fst * f s.snd + w A.snd * f s.fst)
    rw [hw, hw, hm, hm, hd]

theorem zero_res (A s : DualNumber P) :
    leftForm k (connection (Cup.grad k) A s) =
      connection (Cup.deriv k) (leftForm k A) (extend (Cup.left k) s) :=
  connection_res k (Cup.left k) (Cup.left k) (map_add _) (map_mul _) (Cup.square_left k) A s

theorem infinity_res (A s : DualNumber P) :
    rightForm k (connection (Cup.grad k) A s) =
      connection (Cup.deriv k) (rightForm k A) (extend (Cup.right k) s) :=
  connection_res k (Cup.right k) (fun p => Cup.right k p * T (-2))
    (by intros; dsimp only; rw [map_add, add_mul]) (by intros; dsimp only; rw [map_mul]; ring)
    (Cup.square_right k) A s

theorem glue_sections (x : Middle k) (h : Compatible k x) (s : DualNumber P)
    (hs : (transition k x).val * extend (Cup.left k) s = extend (Cup.right k) s) :
    (transition k x).val * leftForm k (connection (Cup.grad k) (forms k x) s) =
      rightForm k (connection (Cup.grad k) (forms k x) s) := by
  rw [zero_res, infinity_res, ← h _, hs]

end
end GLC1.ProjectiveLine.InfLine
