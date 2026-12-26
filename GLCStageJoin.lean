import GLCStageReset
import GLCStageVary
import GLCTrackCoverColimit

/-! The precise square for boundary lifting and a concrete strict action on varying simplices. -/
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

section General
variable {J : Type u} [SmallCategory J] [IsFiltered J]
  (D : J ⥤ Ch k) (d : J → Frame T p)
  (E : J ⥤ SSet.{u+1}) (u : ∀ i, E.obj i ≅ (d i).space (D.obj i))

def aligned (sq : ∀ {i j} (a : i ⟶ j),
    E.map a ≫ (u j).hom ≫ (d j).observe (D.obj j) =
      (u i).hom ≫ (d i).observe (D.obj i) ≫ post T (D.map a)) :
    E ⟶ D ⋙ probes T where
  app i := (u i).hom ≫ (d i).observe (D.obj i)
  naturality i j a := by rw [sq a,assoc]; rfl

theorem lifting [HasColimit E] [HasColimit (D ⋙ probes T)]
    (r : E ⟶ D ⋙ probes T)
    (eq : ∀ i, r.app i = (u i).hom ≫ (d i).observe (D.obj i)) :
    Covers (colimMap r) := by
  apply Batch.map_covers
  intro i
  rw [eq]
  have h := (d i).cover (D.obj i)
  constructor
  · intro y
    obtain ⟨x,hx⟩ := h.point y
    refine ⟨(u i).inv.app _ x,?_⟩
    change ((d i).observe _).app _ ((u i).hom.app _ _) = _
    exact (congrArg (((d i).observe _).app _) (congrFun (NatTrans.congr_app
      (u i).inv_hom_id _) x)).trans hx
  intro n b y e
  obtain ⟨z,hz,hy⟩ := h.lift (b.map (u i).hom) y e
  exact ⟨(u i).inv.app _ z,by
    intro t
    have k := (b.map (u i).hom).project (u i).inv hz t
    exact k.trans (congrFun (NatTrans.congr_app (u i).hom_inv_id _) (b.face t)),by
    change ((d i).observe _).app _ ((u i).hom.app _ _) = _
    exact (congrArg (((d i).observe _).app _) (congrFun (NatTrans.congr_app
      (u i).inv_hom_id _) z)).trans hy⟩
end General

variable {J : Type u} [PartialOrder J] (D : J ⥤ Ch k) (d : J → Frame T p)

abbrev family := Stage.stages (D ⋙ probes T)
  (fun i => (d i).space (D.obj i)) (fun i => (d i).observe (D.obj i))
  (fun i => (d i).extend (D.obj i)) (fun i => (d i).section_eq (D.obj i))

abbrev view : family D d ⟶ D ⋙ probes T :=
  Stage.projection _ _ _ _ (fun i => (d i).section_eq (D.obj i))

theorem square {i j : J} (a : i ⟶ j) :
    (family D d).map a ≫ (d j).observe (D.obj j) =
      (d i).observe (D.obj i) ≫ post T (D.map a) := (view D d).naturality a

theorem all_shells [IsFiltered J] [HasColimit (family D d)] [HasColimit (D ⋙ probes T)] :
    Covers (colimMap (view D d)) :=
  Batch.map_covers _ (fun i => (d i).cover (D.obj i))

def total [NoMaxOrder J] {c : Cocone D}
    (h : IsColimit ((probes T).mapCocone c)) :
    IsColimit (Stage.through (view D d) ((probes T).mapCocone c)) :=
  Stage.universal (D ⋙ probes T) (fun i => (d i).space (D.obj i))
    (fun i => (d i).observe (D.obj i)) (fun i => (d i).extend (D.obj i))
    (fun i => (d i).section_eq (D.obj i)) h

end Moving
end GLCFoundations.FilteredField.CoherentThree.Slice
