import GLCProjectiveLiftMaps

/-! Every system of basis choices gives a functor into the original chart groupoid. Changing choices gives a natural isomorphism with explicitly computed components. -/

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

variable {k} {U V Z : Atlas k}

theorem factor_square (f : U ⟶ V) (x : Generator U) (y : Generator V) :
    (crossing V y).val.val * extend (Cup.left k) (factor f x y).val =
      extend (Cup.right k) (factor f x y).val * (crossing U x).val.val := by
  apply (trivialize V.redL (atRight V y)).injective
  rw [trivialize_apply, trivialize_apply]
  change _ • V.infinity y.val = _ • V.infinity y.val
  rw [mul_comm, mul_smul, cross_apply, ← V.zero_smul, factor_apply, f.zero,
    mul_comm _ (crossing U x).val.val, mul_smul, ← V.infinity_smul,
    factor_apply, f.infinity, ← map_smul, cross_apply]

theorem factor_d (f : U ⟶ V) (x : Generator U) (y : Generator V) :
    Intertwines (Cup.grad k) (potential U.nabla x) (potential V.nabla y) (factor f x y) := by
  intro s
  apply (trivialize V.red y).injective
  rw [trivialize_apply, trivialize_apply, ← in_basis, mul_comm _ s, mul_smul, factor_apply,
    ← map_smul, Matching.op f, in_basis, map_smul, mul_comm (factor f x y).val, mul_smul, factor_apply]

def showMap (f : U ⟶ V) (x : Generator U) (y : Generator V) :
    present U false x ⟶ present V false y :=
  (arrows _ _).symm ⟨factor f x y, (ratio V.red (image f x) y).property, ⟨by
    rw [(present_spec V false y).1, (present_spec U false x).1]
    exact factor_square f x y, by
    rw [(present_spec U false x).2, (present_spec V false y).2]
    exact factor_d f x y⟩, by simp⟩

theorem show_unit (f : U ⟶ V) (x : Generator U) (y : Generator V) :
    unitOf (showMap f x y) = factor f x y :=
  congrArg Subtype.val ((arrows _ _).apply_symm_apply _)

theorem unit_ext {b : Bool} {x y : Line k .geometric b} {f g : x ⟶ y}
    (h : unitOf f = unitOf g) : f = g :=
  (arrows x y).injective (Subtype.ext h)

theorem show_id (x : Generator U) : showMap (𝟙 U) x x = 𝟙 _ :=
  unit_ext ((show_unit _ _ _).trans ((factor_id x).trans (unit_id _).symm))

theorem show_comp (f : U ⟶ V) (g : V ⟶ Z)
    (x : Generator U) (y : Generator V) (z : Generator Z) :
    showMap (f ≫ g) x z = showMap f x y ≫ showMap g y z := by
  apply unit_ext
  rw [unit_comp, show_unit, show_unit, show_unit, factor_comp f g x y z]

variable (k)

abbrev System := ∀ U : Atlas k, Generator U

def chooseAll : System k := fun U => pick U.red

variable {k}

def display (s : System k) : Atlas k ⥤ Line k .geometric false where
  obj U := present U false (s U)
  map {U V} f := showMap f (s U) (s V)
  map_id U := show_id (s U)
  map_comp {U V Z} f g := show_comp f g (s U) (s V) (s Z)

def switchBasis (U : Atlas k) (x y : Generator U) :
    present U false x ≅ present U false y :=
  ⟨showMap (𝟙 U) x y, showMap (𝟙 U) y x, by rw [← show_comp, Category.id_comp, show_id],
    by rw [← show_comp, Category.id_comp, show_id]⟩

def changeSystem (s t : System k) : display s ≅ display t :=
  NatIso.ofComponents (fun U => switchBasis U (s U) (t U)) (by
    intro U V f
    change showMap f (s U) (s V) ≫ showMap (𝟙 V) (s V) (t V) =
      showMap (𝟙 U) (s U) (t U) ≫ showMap f (t U) (t V)
    rw [← show_comp, ← show_comp, Category.comp_id, Category.id_comp])

theorem systems_comp (r s t : System k) :
    changeSystem r s ≪≫ changeSystem s t = changeSystem r t := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  change showMap (𝟙 U) (r U) (s U) ≫ showMap (𝟙 U) (s U) (t U) = showMap (𝟙 U) (r U) (t U)
  rw [← show_comp, Category.id_comp]

end
end GLC1.ProjectiveLine.InfLine
