import GLCProjectiveLiftPoint

/-! The normalized chart comparison retains exactly the isomorphisms preserving the origin functional. The framed module groupoid is contractible. -/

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

variable {k} {U V : Pointed k}

abbrev PointMap (U V : Pointed k) := {f : U.atlas ⟶ V.atlas // Preserves U V f}

instance pointedGroupoid : Groupoid (Pointed k) where
  Hom := PointMap
  id _ := ⟨𝟙 _, fun _ => rfl⟩
  comp f g := ⟨f.val ≫ g.val, fun x => (g.property _).trans (f.property x)⟩
  id_comp f := Subtype.ext (Category.id_comp f.val)
  comp_id f := Subtype.ext (Category.comp_id f.val)
  assoc f g h := Subtype.ext (Category.assoc f.val g.val h.val)
  inv {X Y} f := ⟨Groupoid.inv f.val, fun m => by
    change X.point ((Matching.chart f.val).symm m) = Y.point m
    rw [← f.property, LinearEquiv.apply_symm_apply]⟩
  inv_comp f := Subtype.ext (Groupoid.inv_comp f.val)
  comp_inv f := Subtype.ext (Groupoid.comp_inv f.val)

def pointUnique (U V : Pointed k) : Unique (U ⟶ V) := by
  let x := fixedBasis U
  let y := fixedBasis V
  let e := liftArrows x.val y.val
  let a := normal (present U.atlas false x.val) (present V.atlas false y.val)
  have h : Preserves U V (e.symm a) := by
    apply (preserves_origin _ x y).mpr
    change Rigid.atZero k (e (e.symm a)).val = 0
    rw [Equiv.apply_symm_apply]
    exact normal_origin _ _
  refine ⟨⟨e.symm a,h⟩, fun f => Subtype.ext (show_injective x.val y.val (hom_ext ?_))⟩
  exact ((preserves_origin _ x y).mp f.property).trans ((preserves_origin _ x y).mp h).symm

def fixedObject (U : Pointed k) : Line k .geometric true :=
  let a := present U.atlas false (fixedBasis U).val
  ⟨a.data,a.valid⟩

def fixedMap (f : U ⟶ V) : fixedObject U ⟶ fixedObject V :=
  let g := showMap f.val (fixedBasis U).val (fixedBasis V).val
  arrow g.val ⟨(boundary g).1,
    fun _ => (preserves_origin f.val (fixedBasis U) (fixedBasis V)).mp f.property⟩

theorem fixed_unit (f : U ⟶ V) : unitOf (fixedMap f) =
    factor f.val (fixedBasis U).val (fixedBasis V).val :=
  show_unit f.val (fixedBasis U).val (fixedBasis V).val

def fixedDisplay (k : Type u) [Field k] : Pointed k ⥤ Line k .geometric true where
  obj := fixedObject
  map := fixedMap
  map_id U := (framedUnique (fixedObject U) (fixedObject U)).uniq _ |>.trans
    ((framedUnique _ _).uniq _).symm
  map_comp {U _ Z} _ _ := by
    letI := framedUnique (fixedObject U) (fixedObject Z)
    exact Subsingleton.elim _ _

def normalIso (x y : Line k .geometric true) : x ≅ y :=
  ⟨normal x y, Groupoid.inv (normal x y), Groupoid.comp_inv _, Groupoid.inv_comp _⟩

def fixedEquivalence (k : Type u) [Field k] : Pointed k ≌ Line k .geometric true := by
  letI : (fixedDisplay k).IsEquivalence := {
    faithful := ⟨fun {U V} _ _ _ => by
      letI := pointUnique U V
      exact Subsingleton.elim _ _⟩
    full := ⟨fun {U V} _ => by
      letI := framedUnique ((fixedDisplay k).obj U) ((fixedDisplay k).obj V)
      exact ⟨(pointUnique U V).default, Subsingleton.elim _ _⟩⟩
    essSurj := ⟨fun x => ⟨marked x, ⟨normalIso (fixedObject (marked x)) x⟩⟩⟩ }
  exact (fixedDisplay k).asEquivalence

def basedClassification (k : Type u) [Field k] : Pointed k ≌ Discrete Unit :=
  (fixedEquivalence k).trans (framed k)

end
end GLC1.ProjectiveLine.InfLine
