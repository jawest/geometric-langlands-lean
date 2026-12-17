import GLCProjectiveLiftConnection
import GLCProjectiveInfRaw
import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Basis-free affine matching data. As in InfLine, the disjoint pair of charts
uses the product polynomial algebra. The shared overlap has its own module.
Both restrictions are semilinear and covariant for the signed forms.
No chart or overlap generator lifting the reduction is included. -/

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

/-- On the intersection the frame −dY is X⁻² dX. -/
def jac : W := (T (-2), 0)

theorem right_jac (a : B) :
    rightForm k a = jac k * extend (Cup.right k) a := by
  refine TrivSqZeroExt.ext (mul_comm _ _) ?_
  change Cup.right k a.snd * T (-2) =
    T (-2) * Cup.right k a.snd + 0 * Cup.right k a.fst
  rw [zero_mul, add_zero, mul_comm]

structure Atlas where
  charts : ModuleCat.{u} B
  overlap : ModuleCat.{u} W
  proj : Module.Projective B charts
  projL : Module.Projective W overlap
  red : Reduction (thick P) charts
  redL : Reduction (thick L) overlap
  nabla : Operator (Cup.grad k) red
  nablaL : Operator (Cup.deriv k) redL
  zero : charts →+ overlap
  infinity : charts →+ overlap
  zero_smul : ∀ a : B, ∀ m, zero (a • m) = extend (Cup.left k) a • zero m
  infinity_smul : ∀ a : B, ∀ m, infinity (a • m) = extend (Cup.right k) a • infinity m
  zero_red : ∀ m, redL.read (zero m) = Cup.left k (red.read m)
  infinity_red : ∀ m, redL.read (infinity m) = Cup.right k (red.read m)
  zero_op : ∀ m, nablaL.op (zero m) = zero (nabla.op m)
  infinity_op : ∀ m, nablaL.op (infinity m) = jac k • infinity (nabla.op m)

attribute [instance] Atlas.proj Atlas.projL

variable {k} (U : Atlas k)

abbrev Generator := Lift U.red

def atLeft (x : Generator U) : Lift U.redL :=
  ⟨U.zero x.val, by rw [U.zero_red, x.property, map_one]⟩

def atRight (x : Generator U) : Lift U.redL :=
  ⟨U.infinity x.val, by rw [U.infinity_red, x.property, map_one]⟩

/-- Each restriction sends the lifted chart basis to a basis over the
Laurent algebra. In these coordinates restriction is scalar extension. -/
theorem restrict_bases (x : Generator U) (a : B) :
    U.zero (trivialize U.red x a) =
      trivialize U.redL (atLeft U x) (extend (Cup.left k) a) ∧
    U.infinity (trivialize U.red x a) =
      trivialize U.redL (atRight U x) (extend (Cup.right k) a) :=
  ⟨U.zero_smul a x.val, U.infinity_smul a x.val⟩

theorem left_potential (x : Generator U) :
    potential U.nablaL (atLeft U x) = leftForm k (potential U.nabla x) := by
  apply (trivialize U.redL (atLeft U x)).injective
  rw [trivialize_apply, potential_apply]
  change U.nablaL.op (U.zero x.val) = extend (Cup.left k) (potential U.nabla x) • U.zero x.val
  rw [U.zero_op, ← U.zero_smul, potential_apply]

theorem right_potential (x : Generator U) :
    potential U.nablaL (atRight U x) = rightForm k (potential U.nabla x) := by
  apply (trivialize U.redL (atRight U x)).injective
  rw [trivialize_apply, potential_apply, right_jac, trivialize_apply, mul_smul]
  change U.nablaL.op (U.infinity x.val) =
    jac k • extend (Cup.right k) (potential U.nabla x) • U.infinity x.val
  rw [U.infinity_op, ← U.infinity_smul, potential_apply]

def crossing (x : Generator U) : UnitsOne (thick L) :=
  ratio U.redL (atLeft U x) (atRight U x)

theorem cross_apply (x : Generator U) :
    (crossing U x).val.val • U.infinity x.val = U.zero x.val :=
  transport U.redL _ _

def dataOf (x : Generator U) : Raw k := by
  refine ⟨((crossing U x).val, potential U.nabla x),
    ⟨(crossing U x).property, potential_zero _ (grad_one k) x⟩, ?_⟩
  have h := transport_rule U.nablaL (atLeft U x) (atRight U x)
  rw [left_potential, right_potential] at h
  exact h

def present (b : Bool) (x : Generator U) : Line k .geometric b :=
  (objects k b).symm (dataOf U x)

theorem present_spec (b : Bool) (x : Generator U) :
    transition k (present U b x).data = (crossing U x).val ∧
    forms k (present U b x).data = potential U.nabla x :=
  Prod.ext_iff.mp (congrArg Subtype.val ((objects k b).apply_symm_apply (dataOf U x)))

end
end GLC1.ProjectiveLine.InfLine
