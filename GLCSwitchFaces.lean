import GLCTerminalSystem
import GLCSwitchStages

/-! The comparison commutes with all terminal faces, both at stages and on colimits. -/
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.FilteredField.CoherentThree.Slice
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch)
open CoherentNerve CochainComplex CochainComplex.HomComplex ConeTrack ConeRotation
variable {k : Type u} [Field k] {A B T P : Ch k} {f : A ⟶ B} {g : B ⟶ T} {l : A ⟶ T}

open HigherRight MonoidalCategory PathExtension EndpointPath
open CoherentNerve.Cocones CoherentNerve.Cocones.Assembly
open CoherentNerve.Span (reverse turn clock)
open SimplicialModule
open FieldStages.Mapping (Space)
variable {K L : SSet.{u+1}}

local instance : SimplicialCategory (Ch k) := mappingSimplicialCategory k
variable {U V W Q : Ch k} {w : Track f g l}


namespace Moving
variable {p n : ℕ}

namespace Marked
variable {J : Type u} [PartialOrder J] {D : J ⥤ Ch k} {d : J → Frame T p}
  (x y z : Selection D d)
variable {a b : Marked p}

theorem insert_face (f : a ⟶ b) :
    (induced y a).insert ≫ (diagram y).map f = (induced y b).insert := by
  apply NatTrans.ext
  funext i
  exact coherent y f i

def switchFaces : diagram x ⟶ diagram y where
  app a := (induced x a).switchTo (induced y a)
  naturality := by
    intro a b f
    change (diagram x).map f ≫ (induced x b).project ≫ (induced y b).insert =
      ((induced x a).project ≫ (induced y a).insert) ≫ (diagram y).map f
    rw [← assoc,commute,assoc,insert_face]

theorem switch_agrees :
    switchFaces x y ≫ projection y = projection x := by
  apply NatTrans.ext
  funext a
  exact (induced x a).switch_over (induced y a)

theorem switch_ambient (a : Marked p) :
    x.switchTo y ≫ restrictAll y a = restrictAll x a ≫ (switchFaces x y).app a := by
  have l : y.insert ≫ restrictAll y a = (induced y a).insert := by
    apply NatTrans.ext
    funext i
    rfl
  have h : restrictAll x a ≫ (induced x a).project = x.project := constant x a
  change (x.project ≫ y.insert) ≫ restrictAll y a =
    restrictAll x a ≫ (induced x a).project ≫ (induced y a).insert
  rw [assoc,l,← assoc (restrictAll x a),h]

theorem colim_square [NoMaxOrder J] [HasColimitsOfSize.{u,u} SSet.{u+1}] (f : a ⟶ b) :
    colimMap ((diagram x).map f) ≫ ((induced x b).canonical (induced y b)).hom =
      ((induced x a).canonical (induced y a)).hom ≫ colimMap ((diagram y).map f) := by
  change colimMap ((diagram x).map f) ≫ colimMap ((switchFaces x y).app b) =
    colimMap ((switchFaces x y).app a) ≫ colimMap ((diagram y).map f)
  apply colimit.hom_ext
  intro i
  simp only [ι_colimMap_assoc,ι_colimMap]
  have e := NatTrans.congr_app ((switchFaces x y).naturality f) i
  simp only [NatTrans.comp_app] at e
  rw [← assoc,e,assoc]

end Marked

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
