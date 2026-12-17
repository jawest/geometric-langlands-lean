import GLCProjectiveLiftAtlas

/-! Every geometric presentation is realized by actual free modules on the two charts and the Laurent overlap, using the infinity frame on the overlap. -/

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
local notation "B" => DualNumber P
local notation "W" => DualNumber L

variable {k} {b : Bool}

def dualAlg (f : P →ₐ[k] L) : B →+* W where
  toFun := extend f
  map_zero' := TrivSqZeroExt.ext (map_zero f) (map_zero f)
  map_one' := TrivSqZeroExt.ext (map_one f) (map_zero f)
  map_add' _ _ := TrivSqZeroExt.ext (map_add f _ _) (map_add f _ _)
  map_mul' a c := by
    refine TrivSqZeroExt.ext (map_mul f _ _) ?_
    change f (a.fst * c.snd + a.snd * c.fst) =
      f a.fst * f c.snd + f a.snd * f c.fst
    rw [map_add, map_mul, map_mul]

def leftMap (x : Line k .geometric b) : B →+ W :=
  (AddMonoidHom.mulLeft (transition k x.data).val).comp (dualAlg (Cup.left k)).toAddMonoidHom

theorem infinity_reduced (x : Line k .geometric b) :
    (rightForm k (forms k x.data)).fst = 0 := by
  change Cup.right k 0 * T (-2) = 0
  rw [map_zero, zero_mul]

def standard (x : Line k .geometric b) : Atlas k where
  charts := ModuleCat.of B B
  overlap := ModuleCat.of W W
  proj := inferInstanceAs (Module.Projective B B)
  projL := inferInstanceAs (Module.Projective W W)
  red := regular (thick P)
  redL := regular (thick L)
  nabla := regularOp (Cup.grad k) (grad_add k) (Cup.grad_mul k) (forms k x.data) rfl
  nablaL := regularOp (Cup.deriv k) (map_add _) (Cup.deriv_mul k)
    (rightForm k (forms k x.data)) (infinity_reduced x)
  zero := leftMap x
  infinity := (dualAlg (Cup.right k)).toAddMonoidHom
  zero_smul a s := by
    change (transition k x.data).val * dualAlg (Cup.left k) (a*s) =
      dualAlg (Cup.left k) a * ((transition k x.data).val * dualAlg (Cup.left k) s)
    rw [map_mul, mul_left_comm]
  infinity_smul a s := map_mul (dualAlg (Cup.right k)) a s
  zero_red s := one_mul (Cup.left k (TrivSqZeroExt.fst (s : B)))
  infinity_red _ := rfl
  zero_op s := by
    have h : Compatible k x.data := x.valid
    exact (h (extend (Cup.left k) s)).trans
      (congrArg ((transition k x.data).val * ·) (zero_res k (forms k x.data) s).symm)
  infinity_op s := (infinity_res k (forms k x.data) s).symm.trans
    (right_jac k (connection (Cup.grad k) (forms k x.data) s))

def standardOne (x : Line k .geometric b) : Generator (standard x) :=
  ⟨(1 : B),rfl⟩

theorem standard_crossing (x : Line k .geometric b) :
    (crossing (standard x) (standardOne x)).val = transition k x.data := by
  symm
  apply Units.ext
  apply ratio_unique
  change (transition k x.data).val * dualAlg (Cup.right k) 1 =
    (transition k x.data).val * dualAlg (Cup.left k) 1
  rw [map_one, map_one]

theorem standard_potential (x : Line k .geometric b) :
    potential (standard x).nabla (standardOne x) = forms k x.data := by
  have h := potential_apply (standard x).nabla (standardOne x)
  change potential (standard x).nabla (standardOne x) * 1 =
    extend (Cup.grad k) 1 + forms k x.data * 1 at h
  have e : extend (Cup.grad k) 1 = 0 :=
    TrivSqZeroExt.ext (grad_one k) (Prod.ext (map_zero (RegularDR.chartDer k Side.zero))
      (map_zero (RegularDR.chartDer k Side.infinity)))
  rwa [e, zero_add, mul_one, mul_one] at h

theorem recover (x : Line k .geometric b) :
    present (standard x) b (standardOne x) = x := by
  apply (objects k b).injective
  apply Subtype.ext
  have h := present_spec (standard x) b (standardOne x)
  exact Prod.ext (h.1.trans (standard_crossing x)) (h.2.trans (standard_potential x))

end
end GLC1.ProjectiveLine.InfLine
