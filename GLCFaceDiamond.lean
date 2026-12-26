import GLCFaceStage

/-! The two restrictions to the common edge agree as natural transformations of systems. -/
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

namespace Frame.Pair
variable {J : Type u} [PartialOrder J] {D : J ⥤ Ch k} {d : J → Frame T 3}
  (x : Selection D d)

abbrev west := x.down (e:=fun i => left (d i)) (fun i => leftCut (d i))
abbrev east := x.down (e:=fun i => right (d i)) (fun i => rightCut (d i))
abbrev joint := (west x).down (e:=fun i => common (d i)) (fun i => LC (d i))

def leftMap : x.stages ⟶ (west x).stages :=
  x.along (west x) (fun i => leftCut (d i)) (fun _ => rfl)

def rightMap : x.stages ⟶ (east x).stages :=
  x.along (east x) (fun i => rightCut (d i)) (fun _ => rfl)

def leftEdge : (west x).stages ⟶ (joint x).stages :=
  (west x).along (joint x) (fun i => LC (d i)) (fun _ => rfl)

theorem viaRight (i : J) :
    (east x).lift i ≫ (RC (d i)).restrict (D.obj i) = (joint x).lift i :=
  (FaceSections.intersection _ _ _ _ (commute (d i) (D.obj i)) (x.lift i)).symm

def rightEdge : (east x).stages ⟶ (joint x).stages :=
  (east x).along (joint x) (fun i => RC (d i)) (viaRight x)

theorem natural_diamond :
    leftMap x ≫ leftEdge x = rightMap x ≫ rightEdge x := by
  apply NatTrans.ext
  funext i
  exact commute (d i) (D.obj i)

theorem terminal :
    (leftMap x ≫ leftEdge x) ≫ (joint x).project = x.project := by
  apply NatTrans.ext
  funext i
  change ((leftCut (d i)).restrict (D.obj i) ≫ (LC (d i)).restrict (D.obj i)) ≫
    (common (d i)).observe (D.obj i) = _
  rw [assoc,Cut.observe,Cut.observe]
  rfl

end Frame.Pair

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
