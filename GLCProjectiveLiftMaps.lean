import GLCProjectiveLiftAtlas

/-! Isomorphisms preserve the two reduced coordinates, both operators and both restrictions. -/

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

structure Matching (U V : Atlas k) where
  chart : U.charts ≃ₗ[B] V.charts
  meet : U.overlap ≃ₗ[W] V.overlap
  red : ∀ m, V.red.read (chart m) = U.red.read m
  redL : ∀ n, V.redL.read (meet n) = U.redL.read n
  op : ∀ m, V.nabla.op (chart m) = chart (U.nabla.op m)
  opL : ∀ n, V.nablaL.op (meet n) = meet (U.nablaL.op n)
  zero : ∀ m, V.zero (chart m) = meet (U.zero m)
  infinity : ∀ m, V.infinity (chart m) = meet (U.infinity m)

theorem matching_ext {f g : Matching U V} (h : ∀ x, f.chart x = g.chart x)
    (l : ∀ y, f.meet y = g.meet y) : f = g := by
  have a := LinearEquiv.ext h
  have b := LinearEquiv.ext l
  cases f
  cases g
  congr

def ident (U : Atlas k) : Matching U U where
  chart := LinearEquiv.refl _ _
  meet := LinearEquiv.refl _ _
  red _ := rfl
  redL _ := rfl
  op _ := rfl
  opL _ := rfl
  zero _ := rfl
  infinity _ := rfl

def followed (f : Matching U V) (g : Matching V Z) : Matching U Z where
  chart := f.chart.trans g.chart
  meet := f.meet.trans g.meet
  red x := (g.red _).trans (f.red x)
  redL x := (g.redL _).trans (f.redL x)
  op x := (g.op _).trans (congrArg g.chart (f.op x))
  opL x := (g.opL _).trans (congrArg g.meet (f.opL x))
  zero x := (g.zero _).trans (congrArg g.meet (f.zero x))
  infinity x := (g.infinity _).trans (congrArg g.meet (f.infinity x))

def back (f : Matching U V) : Matching V U where
  chart := f.chart.symm
  meet := f.meet.symm
  red x := by rw [← f.red, LinearEquiv.apply_symm_apply]
  redL x := by rw [← f.redL, LinearEquiv.apply_symm_apply]
  op x := by rw [LinearEquiv.eq_symm_apply, ← f.op, LinearEquiv.apply_symm_apply]
  opL x := by rw [LinearEquiv.eq_symm_apply, ← f.opL, LinearEquiv.apply_symm_apply]
  zero x := by rw [LinearEquiv.eq_symm_apply, ← f.zero, LinearEquiv.apply_symm_apply]
  infinity x := by rw [LinearEquiv.eq_symm_apply, ← f.infinity, LinearEquiv.apply_symm_apply]

instance atlasGroupoid : Groupoid (Atlas k) where
  Hom := Matching
  id := ident
  comp := followed
  id_comp _ := matching_ext (fun _ => rfl) (fun _ => rfl)
  comp_id _ := matching_ext (fun _ => rfl) (fun _ => rfl)
  assoc _ _ _ := matching_ext (fun _ => rfl) (fun _ => rfl)
  inv := back
  inv_comp f := matching_ext f.chart.apply_symm_apply f.meet.apply_symm_apply
  comp_inv f := matching_ext f.chart.symm_apply_apply f.meet.symm_apply_apply

def image (f : U ⟶ V) (x : Generator U) : Generator V :=
  ⟨f.chart x.val, (f.red _).trans x.property⟩

def factor (f : U ⟶ V) (x : Generator U) (y : Generator V) : Bˣ :=
  (ratio V.red (image f x) y).val

theorem factor_apply (f : U ⟶ V) (x : Generator U) (y : Generator V) :
    (factor f x y).val • y.val = f.chart x.val := transport V.red _ _

theorem factor_id (x : Generator U) : factor (𝟙 U) x x = 1 :=
  ratio_id U.red x

theorem factor_comp (f : U ⟶ V) (g : V ⟶ Z)
    (x : Generator U) (y : Generator V) (z : Generator Z) :
    factor (f ≫ g) x z = factor g y z * factor f x y := by
  apply Units.ext
  symm
  apply ratio_unique
  rw [Units.val_mul, mul_comm, mul_smul, factor_apply, ← map_smul, factor_apply]
  rfl

end
end GLC1.ProjectiveLine.InfLine
