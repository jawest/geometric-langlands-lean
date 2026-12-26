import GLCFacePair
import GLCStageJoin

/-! Induce the sections before forming transitions. The restrictions are then natural transformations. -/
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

variable {J : Type u} [PartialOrder J] {D : J ⥤ Ch k} {d : J → Frame T p} {e : J → Frame T n}

structure Selection (D : J ⥤ Ch k) (d : J → Frame T p) where
  lift : ∀ i, R T (D.obj i) ⟶ (d i).space (D.obj i)
  law : ∀ i, lift i ≫ (d i).observe (D.obj i) = 𝟙 _

namespace Selection
def initial (D : J ⥤ Ch k) (d : J → Frame T p) : Selection D d :=
  ⟨fun i => (d i).extend (D.obj i),fun i => (d i).section_eq (D.obj i)⟩

variable (x : Selection D d) (y : Selection D e) (a : ∀ i, Frame.Cut (d i) (e i))

def down (x : Selection D d) (a : ∀ i, Frame.Cut (d i) (e i)) : Selection D e where
  lift i := x.lift i ≫ (a i).restrict _
  law i := by rw [assoc,Frame.Cut.observe,x.law]

abbrev stages := Stage.stages (D ⋙ probes T)
  (fun i => (d i).space (D.obj i)) (fun i => (d i).observe (D.obj i)) x.lift x.law

abbrev project : x.stages ⟶ D ⋙ probes T :=
  Stage.projection (D ⋙ probes T) (fun i => (d i).space (D.obj i))
    (fun i => (d i).observe (D.obj i)) x.lift x.law

theorem criterion {i j : J} (f : i ⟶ j) (hne : i ≠ j) :
    x.stages.map f ≫ (a j).restrict (D.obj j) = (a i).restrict (D.obj i) ≫ y.stages.map f ↔
    post T (D.map f) ≫ x.lift j ≫ (a j).restrict (D.obj j) =
      post T (D.map f) ≫ y.lift j := by
  have p : x.stages.map f = (d i).observe (D.obj i) ≫ post T (D.map f) ≫ x.lift j :=
    dif_neg hne
  have q : y.stages.map f = (e i).observe (D.obj i) ≫ post T (D.map f) ≫ y.lift j :=
    dif_neg hne
  rw [p,q]
  exact FaceSections.transition_iff _ _ (x.lift i) (x.law i) _ _ ((a i).observe _) _ _ _

def along (h : ∀ i, x.lift i ≫ (a i).restrict (D.obj i) = y.lift i) :
    x.stages ⟶ y.stages where
  app i := (a i).restrict _
  naturality := by
    intro i j f
    by_cases he : i = j
    · subst j
      rw [Subsingleton.elim f (𝟙 _),x.stages.map_id,y.stages.map_id,id_comp,comp_id]
    exact (criterion x y a f he).mpr (by rw [h j])

theorem over (h : ∀ i, x.lift i ≫ (a i).restrict (D.obj i) = y.lift i) :
    x.along y a h ≫ y.project = x.project := by
  apply NatTrans.ext
  funext i
  exact (a i).observe (D.obj i)

def universal [NoMaxOrder J] {c : Cocone D}
    (h : IsColimit ((probes T).mapCocone c)) :
    IsColimit (Stage.through x.project ((probes T).mapCocone c)) :=
  Stage.universal (D ⋙ probes T) (fun i => (d i).space (D.obj i))
    (fun i => (d i).observe (D.obj i)) x.lift x.law h

end Selection

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
