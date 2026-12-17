import GLCProjectiveInfClassify
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-! Allow a freely chosen lift of the frame at zero. Its compatibility triangle is exactly multiplication by the evaluated dual-number unit. Choosing the chart basis yields an equivalent category. -/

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

abbrev WithFrame := StructuredArrow (SingleObj.star (Multiplicative k)) (evaluation k)

def frameScalar (x : WithFrame k) : k := Multiplicative.toAdd x.hom

def frameUnit (x : WithFrame k) : (DualNumber k)ˣ := step (frameScalar k x)

theorem frame_equation (x y : WithFrame k) (f : x.right ⟶ y.right) :
    x.hom ≫ (evaluation k).map f = y.hom ↔
      Rigid.atZero k f.val + frameScalar k x = frameScalar k y := by
  change Multiplicative.ofAdd (_ + _) = Multiplicative.ofAdd _ ↔ _
  exact Multiplicative.ofAdd.injective.eq_iff

theorem frame_square (x y : WithFrame k) (f : x.right ⟶ y.right) :
    x.hom ≫ (evaluation k).map f = y.hom ↔
      atOrigin k f.val * (frameUnit k x).val = (frameUnit k y).val := by
  rw [frame_equation, evaluate]
  change _ ↔ (step _ * step _).val = (step _).val
  rw [← Units.ext_iff, ← step_add, step_injective.eq_iff]

def frameUnique (x y : WithFrame k) : Unique (x ⟶ y) := by
  let f := (homEquiv x.right y.right).symm (frameScalar k y - frameScalar k x)
  have e : Rigid.atZero k f.val = frameScalar k y - frameScalar k x :=
    (homEquiv x.right y.right).apply_symm_apply _
  refine ⟨⟨StructuredArrow.homMk f ((frame_equation k x y f).mpr
    (e.symm ▸ sub_add_cancel _ _))⟩, ?_⟩
  intro g
  apply StructuredArrow.hom_ext
  exact hom_ext ((eq_sub_iff_add_eq.mpr ((frame_equation k x y g.right).mp
    (StructuredArrow.w g))).trans e.symm)

def fixBasis : Line k .geometric true ⥤ WithFrame k where
  obj x := StructuredArrow.mk (Y := (forgetFrame k).obj x) (𝟙 _)
  map f := StructuredArrow.homMk ((forgetFrame k).map f)
    (by
      change Rigid.atZero k f.val + 0 = 0
      rw [add_zero, (boundary f).2 rfl])
  map_id _ := StructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := StructuredArrow.hom_ext _ _ rfl

def normalizeFrame : Line k .geometric true ≌ WithFrame k := by
  have sub (x y : WithFrame k) : Subsingleton (x ⟶ y) := (frameUnique k x y).instSubsingleton
  letI : (fixBasis k).IsEquivalence := {
    faithful := ⟨fun {x y} _ _ _ => by
      letI := framedUnique x y
      exact Subsingleton.elim _ _⟩
    full := ⟨fun {x y} _ => ⟨normal x y, (sub _ _).elim _ _⟩⟩
    essSurj := ⟨fun y => ⟨trivial k .geometric true, ⟨⟨(frameUnique k _ y).default,
      (frameUnique k y _).default, (sub _ _).elim _ _, (sub _ _).elim _ _⟩⟩⟩⟩ }
  exact (fixBasis k).asEquivalence

def contractible : WithFrame k ≌ Discrete Unit := (normalizeFrame k).symm.trans (framed k)

end
end GLC1.ProjectiveLine.InfLine
