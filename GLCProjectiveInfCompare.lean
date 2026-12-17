import GLCProjectiveInfGroupoid

/-! Linearization and its inverse keep the entire gauge, including any constant component. The normalized primitive from the signed complex describes the remaining freedom on each Hom. -/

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

def readAs (m n : Model) (b : Bool) : Line k m b ⥤ Line k n b where
  obj x := ⟨x.data, (admissible_iff k n _).mpr (closed x)⟩
  map f := arrow f.val (boundary f)
  map_id _ := rfl
  map_comp _ _ := rfl

def linearize (b : Bool) : Line k .geometric b ≌ Line k .linear b where
  functor := readAs k .geometric .linear b
  inverse := readAs k .linear .geometric b
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp _ := Category.id_comp _

theorem read_arrow {b : Bool} {x y : Line k .geometric b} (f : x ⟶ y) :
    dZero k ((linearize k b).functor.map f).val = x.data - y.data :=
  (boundary f).1

theorem gauge_forget {b : Bool} {x y : Line k .linear b} (f : x ⟶ y) :
    unitOf ((linearize k b).inverse.map f) = step (Cup.charts k f.val) := rfl

def trivial (m : Model) (b : Bool) : Line k m b :=
  ⟨0, (admissible_iff k m _).mpr (map_zero _)⟩

variable {k} {m : Model} {b : Bool}

def normal (x y : Line k m b) : x ⟶ y :=
  arrow (Rigid.hOne k (x.data - y.data)) ⟨by
    have h := Rigid.level_one k (x.data - y.data)
    rw [map_sub (dOne k), closed, closed, sub_zero, map_zero, zero_add] at h
    exact h.symm,
    fun _ => Rigid.lift_based k _⟩

theorem normal_origin (x y : Line k m b) : Rigid.atZero k (normal x y).val = 0 :=
  Rigid.lift_based k _

theorem split {x y : Line k m b} (f : x ⟶ y) :
    f.val = (normal x y).val + diagonal k (Rigid.atZero k f.val) := by
  have h := Rigid.level_zero k f.val
  rw [(boundary f).1] at h
  exact h

theorem hom_ext {x y : Line k m b} {f g : x ⟶ y}
    (h : Rigid.atZero k f.val = Rigid.atZero k g.val) : f = g := by
  exact Subtype.ext ((split f).trans ((congrArg
    (fun t => (normal x y).val + diagonal k t) h).trans (split g).symm))

def framedUnique (x y : Line k m true) : Unique (x ⟶ y) where
  default := normal x y
  uniq f := hom_ext (((boundary f).2 rfl).trans (normal_origin x y).symm)

def homEquiv (x y : Line k m false) : (x ⟶ y) ≃ k where
  toFun f := Rigid.atZero k f.val
  invFun c := arrow ((normal x y).val + diagonal k c)
    ⟨by rw [map_add, (boundary (normal x y)).1, diagonal_closed, add_zero], by simp⟩
  left_inv f := Subtype.ext (split f).symm
  right_inv c := by
    change Rigid.atZero k ((normal x y).val + diagonal k c) = c
    rw [map_add, normal_origin, Rigid.augment, zero_add]

end
end GLC1.ProjectiveLine.InfLine
