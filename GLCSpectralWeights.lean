import GLCSpectralCellLocalization
import Mathlib.CategoryTheory.Pi.Basic

/-! # Character weights of exterior dg modules and the pointwise ordinary derived model -/

open CategoryTheory CategoryTheory.Limits
namespace GLCSpectral.Weight
noncomputable section
universe u v w r
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {C : Type v} [Category.{w} C] {I : Type r}

/-- Every integer is allowed a nonzero fibre. -/
abbrev Family (k : Type u) [Field k] := ℤ → DG k

abbrev Derived (k : Type u) [Field k] := ℤ → (qis k).Localization

def localize (k : Type u) [Field k] : Family k ⥤ Derived k where
  obj X d := (qis k).Q.obj (X d)
  map f d := (qis k).Q.map (f d)
  map_id X := funext fun d => (qis k).Q.map_id (X d)
  map_comp f g := funext fun d => (qis k).Q.map_comp (f d) (g d)

def move (m : ℤ) : (ℤ → C) ⥤ (ℤ → C) where
  obj X d := X (d-m)
  map f d := f (d-m)

theorem move_add (m n : ℤ) (X : ℤ → C) :
    (move n).obj ((move m).obj X) = (move (m+n)).obj X := by
  funext d
  exact congrArg X (show d-n-m = d-(m+n) by omega)

theorem move_back (m : ℤ) (X : ℤ → C) :
    (move (-m)).obj ((move m).obj X) = X := by
  funext d
  exact congrArg X (show d- -m-m = d by omega)

theorem strict_laws (X : Family k) (m d j : ℤ) :
    (((move m).obj X) d).M.gr j = (X (d-m)).M.gr j ∧
    (((move m).obj X) d).M.diff = (X (d-m)).M.diff ∧
    (((move m).obj X) d).M.act = (X (d-m)).M.act := ⟨rfl,rfl,rfl⟩

theorem move_localize (m : ℤ) (X : Family k) :
    (localize k).obj ((move m).obj X) = (move m).obj ((localize k).obj X) := rfl

def single (a : ℤ) (A : DG k) : Family k := fun d => if d = a then A else emptyDG k

theorem move_single (a m : ℤ) (A : DG k) :
    (move m).obj (single a A) = single (a+m) A := by
  funext d
  change (if d-m = a then A else emptyDG k) = if d = a+m then A else emptyDG k
  simp only [sub_eq_iff_eq_add]

theorem origin (A : DG k) :
    (move 1).obj (single 0 A) = single 1 A ∧
    (move (-1)).obj (single 1 A) = single 0 A := by
  simp only [move_single,zero_add,add_neg_cancel,and_self]

theorem empty_zero (k : Type u) [Field k] : IsZero ((qis k).Q.obj (emptyDG k)) := by
  apply (localized_zero_iff (qis k) (qis k).Q _).mpr
  apply congrArg (qis k).Q.map
  exact Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)

theorem off (a : ℤ) (A : DG k) {d : ℤ} (h : d ≠ a) :
    IsZero ((localize k).obj (single a A) d) := by
  change IsZero ((qis k).Q.obj (if d = a then A else emptyDG k))
  rw [if_neg h]
  exact empty_zero k

theorem at_weight (a : ℤ) (A : DG k) :
    (localize k).obj (single a A) a = (qis k).Q.obj A := by
  change (qis k).Q.obj (if a = a then A else emptyDG k) = _
  rw [if_pos rfl]

end
end GLCSpectral.Weight
