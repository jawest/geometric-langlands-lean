import GLCTerminalCut
import GLCFaceStage

/-! A single ambient selection induces a functor of stage systems over the probe diagram. -/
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
  (x : Selection D d) {a b c : Marked p}

abbrev induced (a : Marked p) :=
  x.down (e:=fun i => face (d i) a) (fun i => ambient (d i) a)

theorem coherent (f : a ⟶ b) (i : J) :
    (induced x a).lift i ≫ (cut (d i) f).restrict (D.obj i) = (induced x b).lift i := by
  change (x.lift i ≫ (ambient (d i) a).restrict _) ≫ _ =
    x.lift i ≫ (ambient (d i) b).restrict _
  rw [assoc,via]

def action (f : a ⟶ b) : (induced x a).stages ⟶ (induced x b).stages :=
  (induced x a).along (induced x b) (fun i => cut (d i) f) (coherent x f)

def diagram : Marked p ⥤ J ⥤ SSet.{u+1} where
  obj a := (induced x a).stages
  map f := action x f
  map_id a := by
    apply NatTrans.ext
    funext i
    exact identity (d i) a (D.obj i)
  map_comp f g := by
    apply NatTrans.ext
    funext i
    exact (compose (d i) f g (D.obj i)).symm

def restrictAll (a : Marked p) : x.stages ⟶ (diagram x).obj a :=
  x.along (induced x a) (fun i => ambient (d i) a) (fun _ => rfl)

theorem viaFace (f : a ⟶ b) :
    restrictAll x a ≫ (diagram x).map f = restrictAll x b := by
  apply NatTrans.ext
  funext i
  exact via (d i) f (D.obj i)

def sections : (CategoryTheory.Functor.const (Marked p)).obj x.stages ⟶ diagram x where
  app := restrictAll x
  naturality _ b f := (id_comp (restrictAll x b)).trans (viaFace x f).symm

theorem commute (f : a ⟶ b) :
    (diagram x).map f ≫ (induced x b).project = (induced x a).project :=
  (induced x a).over (induced x b) (fun i => cut (d i) f) (coherent x f)

def projection : diagram x ⟶ (CategoryTheory.Functor.const (Marked p)).obj (D ⋙ probes T) where
  app a := (induced x a).project
  naturality a _ f := (commute x f).trans (comp_id (induced x a).project).symm

theorem constant (a : Marked p) :
    (sections x).app a ≫ (projection x).app a = x.project :=
  x.over (induced x a) (fun i => ambient (d i) a) (fun _ => rfl)

abbrev tipCocone (a : Marked p) (t : Cocone D) :=
  Stage.through (induced x a).project ((probes T).mapCocone t)

theorem compare (f : a ⟶ b) (t : Cocone D) :
    (diagram x).map f ≫ (induced x b).project ≫ ((probes T).mapCocone t).ι =
      (induced x a).project ≫ ((probes T).mapCocone t).ι := by
  rw [← assoc,commute]

def universal [NoMaxOrder J] (a : Marked p) {t : Cocone D}
    (h : IsColimit ((probes T).mapCocone t)) : IsColimit (tipCocone x a t) :=
  (induced x a).universal (c:=t) h

theorem covers [IsFiltered J] (a : Marked p)
    [HasColimit ((induced x a).stages)] [HasColimit (D ⋙ probes T)] :
    Covers (colimMap (induced x a).project) :=
  lifting D (fun i => face (d i) a) (induced x a).stages
    (fun _ => Iso.refl _) (induced x a).project (fun i => (id_comp ((face (d i) a).observe (D.obj i))).symm)

end Marked

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
