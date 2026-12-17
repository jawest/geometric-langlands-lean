import GLCProjectiveInfGauge

/-! The geometric presentation imposes unit squares and intertwining on all sections. The linear presentation uses only the signed complex. Composition retains all gauge parameters. -/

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

inductive Model
  | geometric
  | linear

def Admissible (m : Model) (x : Middle k) : Prop :=
  match m with
  | .geometric => Compatible k x
  | .linear => dOne k x = 0

def Allows (m : Model) (b : Bool) (x y : Middle k) (a : Pairs k) : Prop :=
  match m with
  | .geometric => Change k b x y a
  | .linear => Boundary k b x y a

theorem admissible_iff (m : Model) (x : Middle k) :
    Admissible k m x ↔ dOne k x = 0 := by
  cases m
  · exact compatible_iff k x
  · rfl

theorem allows_iff (m : Model) (b : Bool) (x y : Middle k) (a : Pairs k) :
    Allows k m b x y a ↔ Boundary k b x y a := by
  cases m
  · exact change_iff k b x y a
  · rfl

structure Line (m : Model) (based : Bool) where
  data : Middle k
  valid : Admissible k m data

variable {k} {m : Model} {b : Bool}

theorem closed (x : Line k m b) : dOne k x.data = 0 :=
  (admissible_iff k m x.data).mp x.valid

abbrev Arrow (x y : Line k m b) := {a : Pairs k // Allows k m b x.data y.data a}

def arrow {x y : Line k m b} (a : Pairs k) (h : Boundary k b x.data y.data a) : Arrow x y :=
  ⟨a, (allows_iff k m b _ _ _).mpr h⟩

theorem boundary {x y : Line k m b} (f : Arrow x y) :
    Boundary k b x.data y.data f.val := (allows_iff k m b _ _ _).mp f.property

def compose {x y z : Line k m b} (f : Arrow x y) (g : Arrow y z) : Arrow x z :=
  arrow (f.val + g.val) ⟨by rw [map_add, (boundary f).1, (boundary g).1, sub_add_sub_cancel],
    fun h => by rw [map_add, (boundary f).2 h, (boundary g).2 h, add_zero]⟩

def reverse {x y : Line k m b} (f : Arrow x y) : Arrow y x :=
  arrow (-f.val) ⟨by rw [map_neg, (boundary f).1, neg_sub],
    fun h => by rw [map_neg, (boundary f).2 h, neg_zero]⟩

instance groupoid : Groupoid (Line k m b) where
  Hom := Arrow
  id x := arrow 0 ⟨by rw [map_zero, sub_self], fun _ => map_zero _⟩
  comp := compose
  id_comp f := Subtype.ext (zero_add f.val)
  comp_id f := Subtype.ext (add_zero f.val)
  assoc f g h := Subtype.ext (add_assoc f.val g.val h.val)
  inv := reverse
  inv_comp f := Subtype.ext (neg_add_cancel f.val)
  comp_inv f := Subtype.ext (add_neg_cancel f.val)

def unitOf {x y : Line k .geometric b} (f : x ⟶ y) : (DualNumber P)ˣ := gauge k f.val

theorem unit_id (x : Line k .geometric b) : unitOf (𝟙 x) = 1 :=
  (congrArg step (map_zero (Cup.charts k))).trans step_zero

theorem unit_comp {x y z : Line k .geometric b} (f : x ⟶ y) (g : y ⟶ z) :
    unitOf (f ≫ g) = unitOf g * unitOf f := by
  change step (Cup.charts k (f.val + g.val)) = step _ * step _
  rw [map_add, add_comm, step_add]

theorem unit_inv {x y : Line k .geometric b} (f : x ⟶ y) :
    unitOf (Groupoid.inv f) = (unitOf f)⁻¹ :=
  (congrArg step (map_neg (Cup.charts k) f.val)).trans (step_neg _)

end
end GLC1.ProjectiveLine.InfLine
