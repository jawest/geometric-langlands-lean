import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.Ring

open Polynomial
namespace GLCJet.DGExponential
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

abbrev P := Polynomial ℚ
local notation "x" => (X : P)

/-- The underlying two-term differential of Q[x]⊗Λ(u), with du=x². -/
def bd (p : P) : P := x^2 * p
def I : Ideal P := Ideal.span {x^2}
def cls : P →+* P ⧸ I := Ideal.Quotient.mk I

theorem variable_square_class : (cls x)^2 = 0 := by
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

theorem variable_class_nonzero : cls x ≠ 0 := by
  intro h
  have hm : x ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
  have hd : x^2 ∣ x := Ideal.mem_span_singleton.mp hm
  have hz := (X_pow_dvd_iff.mp hd) 1 (by decide)
  simp at hz

theorem variable_not_nilpotent : ¬ IsNilpotent x := fun h => X_ne_zero h.eq_zero

theorem exp_class : IsNilpotent.exp (cls x) = 1 + cls x := by
  rw [IsNilpotent.exp_eq_sum variable_square_class]
  simp [Finset.sum_range_succ, Nat.factorial]

def plus (p : P) := (1+x)*p
def minus (p : P) := (1-x)*p

theorem plus_chain (p : P) : bd (plus p) = plus (bd p) := by unfold bd plus; ring

/-- The two degree components of the inverse defect are d∘h and h∘d,
respectively, where h is negative identity between the free degree-zero
and degree-minus-one polynomial modules. -/
theorem inverse_defect (p : P) :
    minus (plus p) - p = bd (-p) ∧ minus (plus p) - p = -(bd p) := by
  constructor <;> unfold bd plus minus <;> ring

theorem inverse_defect_other (p : P) :
    plus (minus p) - p = bd (-p) ∧ plus (minus p) - p = -(bd p) := by
  constructor <;> unfold bd plus minus <;> ring

theorem plus_no_strict_unit : ¬ IsUnit (1 + x) := by
  rw [add_comm]
  apply not_isUnit_of_degree_pos
  rw [show (1:P) = C 1 by simp, degree_X_add_C]
  decide

def edge0 (p : P) := p.comp (x+x^2)
def edgeMinus (p : P) := (1+x)^2 * edge0 p

theorem edge_commutes (p : P) : bd (edgeMinus p) = edge0 (bd p) := by
  unfold bd edgeMinus edge0
  rw [mul_comp,pow_comp,X_comp]
  ring

theorem edge_same_class_on_x : cls (edge0 x) = cls x := by
  rw [edge0,X_comp,map_add,map_pow,variable_square_class,add_zero]

theorem edge_frames_differ_by_boundary :
    edge0 (1+x) - (1+x) = bd 1 := by
  unfold edge0 bd
  rw [add_comp,one_comp,X_comp,mul_one]
  ring

theorem edge_frames_not_strict : edge0 (1+x) ≠ 1+x := by
  intro e
  have h := edge_frames_differ_by_boundary
  rw [e,sub_self,bd,mul_one] at h
  exact (pow_ne_zero _ X_ne_zero) h.symm

theorem boundary_range (p : P) : p ∈ I ↔ ∃ q, bd q = p := by
  rw [I, Ideal.mem_span_singleton]
  constructor <;> rintro ⟨q,h⟩ <;> exact ⟨q,h.symm⟩

theorem boundary_injective : Function.Injective bd := by
  intro p q h
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) h

theorem edge_semilinear (p q : P) :
    edgeMinus (p*q) = edge0 p * edgeMinus q := by
  unfold edgeMinus edge0
  rw [mul_comp]
  ring

theorem frame_ratio_in_homology :
    cls (1+x) = IsNilpotent.exp (cls x) := by
  rw [map_add,map_one,exp_class]

end
end GLCJet.DGExponential
