import GLCProjectiveLiftAlign
import GLCProjectiveLiftPresent

/-! Lifting a gauge to a matching module isomorphism. Its action on a single lifted generator determines both component maps. -/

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

variable {k} {U V : Atlas k}

theorem show_injective (x : Generator U) (y : Generator V) :
    Function.Injective (fun f : U ⟶ V => showMap f x y) := by
  intro f g h
  have e := (show_unit f x y).symm.trans ((congrArg unitOf h).trans (show_unit g x y))
  exact determined x ((factor_apply f x y).symm.trans
    ((congrArg (fun a : Bˣ => a.val • y.val) e).trans (factor_apply g x y)))

theorem same_source {X Y Z : Line k .geometric false} (f : X ⟶ Z) (g : Y ⟶ Z)
    (h : unitOf f = unitOf g) : X.data = Y.data := by
  have e : f.val = g.val := (Cup.charts k).injective (step_injective h)
  exact sub_left_injective ((boundary f).1.symm.trans
    ((congrArg (dZero k) e).trans (boundary g).1))

theorem show_surjective (x : Generator U) (y : Generator V) :
    Function.Surjective (fun f : U ⟶ V => showMap f x y) := by
  intro f
  let y' : Generator V := move V.red ⟨unitOf f,rfl⟩ y
  have r : unitOf f = factor (𝟙 V) y' y :=
    Units.ext (ratio_unique V.red y' y _ rfl)
  have e : (present U false x).data = (present V false y').data :=
    same_source f (showMap (𝟙 V) y' y) (r.trans (show_unit _ _ _).symm)
  have ht := (present_spec U false x).1.symm.trans
    ((congrArg (transition k) e).trans (present_spec V false y').1)
  have ha := (present_spec U false x).2.symm.trans
    ((congrArg (forms k) e).trans (present_spec V false y').2)
  let g : U ⟶ V := identify x y' ht ha
  have v : g.chart x.val = y'.val := align_basis x y'
  have t : unitOf f = factor g x y :=
    Units.ext (ratio_unique V.red (image g x) y _ v.symm)
  exact ⟨g, unit_ext ((show_unit g x y).trans t.symm)⟩

def liftArrows (x : Generator U) (y : Generator V) :
    (U ⟶ V) ≃ (present U false x ⟶ present V false y) :=
  Equiv.ofBijective (fun f => showMap f x y) ⟨show_injective x y, show_surjective x y⟩

end
end GLC1.ProjectiveLine.InfLine
