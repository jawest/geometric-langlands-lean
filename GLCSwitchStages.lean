import GLCSwitchColimit
import GLCFaceStage

/-! Changing a whole ambient selection in both directions. -/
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

namespace Selection
variable {J : Type u} [PartialOrder J] {D : J ⥤ Ch k} {d : J → Frame T p}
  (x y z : Selection D d)

def insert : D ⋙ probes T ⟶ x.stages where
  app := x.lift
  naturality := by
    intro i j a
    by_cases h : i = j
    · subst j
      rw [Subsingleton.elim a (𝟙 _),(D ⋙ probes T).map_id,x.stages.map_id,id_comp,comp_id]
    have step : x.stages.map a = x.project.app i ≫ (D ⋙ probes T).map a ≫ x.lift j :=
      dif_neg h
    have eq : x.lift i ≫ x.project.app i = 𝟙 _ := x.law i
    rw [step,← assoc (x.lift i),eq,id_comp]

theorem cancel : x.insert ≫ x.project = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  exact x.law i

def switchTo : x.stages ⟶ y.stages := x.project ≫ y.insert

theorem switch_app (i : J) :
    (x.switchTo y).app i = (d i).observe (D.obj i) ≫ y.lift i := rfl

theorem switch_over : x.switchTo y ≫ y.project = x.project := by
  unfold switchTo
  rw [assoc,cancel,comp_id]

theorem switch_comp : x.switchTo y ≫ y.switchTo z = x.switchTo z := by
  change x.switchTo y ≫ y.project ≫ z.insert = x.project ≫ z.insert
  rw [← assoc,switch_over]

theorem switch_legs (t : Cocone D) :
    x.switchTo y ≫ y.project ≫ ((probes T).mapCocone t).ι =
      x.project ≫ ((probes T).mapCocone t).ι := by
  rw [← assoc,switch_over]

theorem eventual [NoMaxOrder J] : Stage.EventuallyFactors x.project :=
  Stage.factors (D ⋙ probes T) (fun i => (d i).space (D.obj i))
    (fun i => (d i).observe (D.obj i)) x.lift x.law

def canonical [NoMaxOrder J] [HasColimit x.stages] [HasColimit y.stages] :
    colimit x.stages ≅ colimit y.stages :=
  Stage.colim_iso x.eventual y.eventual (x.switch_over y) (y.switch_over x)

theorem unique [NoMaxOrder J] [HasColimit x.stages] [HasColimit y.stages]
    (a : x.stages ⟶ y.stages) (h : a ≫ y.project = x.project) :
    colimMap a = (x.canonical y).hom :=
  Stage.colim_unique y.eventual (h.trans (x.switch_over y).symm)

end Selection

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
