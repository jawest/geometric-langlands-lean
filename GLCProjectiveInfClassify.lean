import GLCProjectiveInfCompare
import Mathlib.CategoryTheory.SingleObj

/-! The framed groupoid is equivalent to a point. Without the frame, evaluation identifies it with the one-object groupoid of the additive group of the field. -/

open CategoryTheory
namespace GLC1.ProjectiveLine.InfLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 160000

open Polynomial TwoChart Forms Cech DeRham Sections
open LaurentPolynomial (T)
variable (k : Type u) [Field k]
local notation "P" => (k[X] × k[X])
local notation "L" => LaurentPolynomial k

def evaluation : Line k .geometric false ⥤ SingleObj (Multiplicative k) where
  obj _ := SingleObj.star _
  map f := Multiplicative.ofAdd (Rigid.atZero k f.val)
  map_id _ := congrArg Multiplicative.ofAdd (map_zero (Rigid.atZero k))
  map_comp f g := congrArg Multiplicative.ofAdd ((map_add (Rigid.atZero k) f.val g.val).trans
    (add_comm _ _))

def unframed : Line k .geometric false ≌ SingleObj (Multiplicative k) := by
  letI : (evaluation k).IsEquivalence := {
    faithful := ⟨fun h => hom_ext (congrArg Multiplicative.toAdd h)⟩
    full := ⟨fun {x y} a => (homEquiv x y).surjective (Multiplicative.toAdd a)⟩
    essSurj := ⟨fun _ => ⟨trivial k .geometric false, ⟨Iso.refl _⟩⟩⟩ }
  exact (evaluation k).asEquivalence

def framed : Line k .geometric true ≌ Discrete Unit := by
  let F : Line k .geometric true ⥤ Discrete Unit := (Functor.const _).obj (Discrete.mk ())
  letI : F.IsEquivalence := {
    faithful := ⟨fun {x y} _ _ _ => by
      letI := framedUnique x y
      exact Subsingleton.elim _ _⟩
    full := ⟨fun {x y} _ => ⟨normal x y, Subsingleton.elim _ _⟩⟩
    essSurj := ⟨fun y => ⟨trivial k .geometric true, ⟨eqToIso (Subsingleton.elim _ y)⟩⟩⟩ }
  exact F.asEquivalence

def forgetFrame : Line k .geometric true ⥤ Line k .geometric false where
  obj x := ⟨x.data, x.valid⟩
  map f := arrow f.val ⟨(boundary f).1, by simp⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem framed_evaluation {x y : Line k .geometric true} (f : x ⟶ y) :
    (forgetFrame k ⋙ evaluation k).map f = Multiplicative.ofAdd (0 : k) :=
  congrArg Multiplicative.ofAdd ((boundary f).2 rfl)

def scalar (x : Line k .geometric false) (c : k) : x ≅ x :=
  let f : x ⟶ x := arrow (x := x) (y := x) (diagonal k c)
    ⟨by rw [diagonal_closed, sub_self], by simp⟩
  ⟨f, Groupoid.inv f, Groupoid.comp_inv f, Groupoid.inv_comp f⟩

theorem scalar_unit (x : Line k .geometric false) (c : k) :
    unitOf (scalar k x c).hom = step (C c, C c) :=
  congrArg step (diagonal_apply k c)

theorem scalar_origin (x : Line k .geometric false) (c : k) :
    (evaluation k).map (scalar k x c).hom = Multiplicative.ofAdd c :=
  congrArg Multiplicative.ofAdd (Rigid.augment k c)

theorem all_aut (x : Line k .geometric false) (f : x ≅ x) :
    ∃! c : k, scalar k x c = f := by
  have h (c : k) : homEquiv x x (scalar k x c).hom = c := Rigid.augment k c
  exact ⟨homEquiv x x f.hom, Iso.ext ((homEquiv x x).injective (h _)),
    fun c e => (h c).symm.trans (congrArg (fun g : x ≅ x => homEquiv x x g.hom) e)⟩

theorem nontrivial_aut :
    scalar k (trivial k .geometric false) 1 ≠ Iso.refl _ := by
  intro e
  have h := scalar_origin k (trivial k .geometric false) 1
  rw [e, Iso.refl_hom, (evaluation k).map_id] at h
  exact zero_ne_one (congrArg Multiplicative.toAdd h : (0 : k) = 1)

end
end GLC1.ProjectiveLine.InfLine
