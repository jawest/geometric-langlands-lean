import GLCProjectiveInfGroupoid
import GLCProjectiveInfRestrict

/-! Every raw trivialized lift and every horizontal unit on it is represented uniquely. The frame, when imposed, is the basis at zero fixed in the chart. -/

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

/-- A transition reducing to the identity and a pair of connection forms reducing to
zero. The test for being horizontal quantifies over the whole overlap ring. -/
def Raw : Type u :=
  {p : (DualNumber L)ˣ × DualNumber P //
    (p.1.val.fst = 1 ∧ p.2.fst = 0) ∧
    Intertwines (Cup.deriv k) (leftForm k p.2) (rightForm k p.2) p.1}

def realize (b : Bool) (x : Line k .geometric b) : Raw k :=
  ⟨(transition k x.data, forms k x.data), ⟨rfl,rfl⟩, x.valid⟩

def objects (b : Bool) : Line k .geometric b ≃ Raw k := by
  apply Equiv.ofBijective (realize k b)
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ h
    have p : (transition k x, forms k x) = (transition k y, forms k y) :=
      congrArg Subtype.val h
    have e : x = y := (all_data k (transition k y) (forms k y) rfl rfl).unique
      (Prod.ext_iff.mp p) ⟨rfl,rfl⟩
    cases e
    rfl
  · rintro ⟨⟨t,A⟩,⟨ht,hA⟩,h⟩
    obtain ⟨x, ⟨rfl,rfl⟩, _⟩ := all_data k t A ht hA
    exact ⟨⟨x,h⟩, rfl⟩

variable {k} {b : Bool} (x y : Line k .geometric b)

def RawMap : Type u :=
  {u : (DualNumber P)ˣ // u.val.fst = 1 ∧
    (((transition k y.data).val * extend (Cup.left k) u.val =
      extend (Cup.right k) u.val * (transition k x.data).val) ∧
    Intertwines (Cup.grad k) (forms k x.data) (forms k y.data) u) ∧
    (b = true → extend (fun p : P => p.1.eval 0) u.val = 1)}

def realizeMap (f : x ⟶ y) : RawMap x y := ⟨unitOf f, rfl, f.property⟩

def arrows : (x ⟶ y) ≃ RawMap x y := by
  apply Equiv.ofBijective (realizeMap x y)
  constructor
  · intro f g h
    have e : gauge k f.val = gauge k g.val := congrArg Subtype.val h
    exact Subtype.ext ((Cup.charts k).injective (step_injective e))
  · rintro ⟨u,hu,h⟩
    obtain ⟨a,rfl,_⟩ := all_gauges k u hu
    exact ⟨⟨a,h⟩, rfl⟩

end
end GLC1.ProjectiveLine.InfLine
