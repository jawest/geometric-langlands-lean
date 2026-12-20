import GLCApexFillInitial
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 600000
noncomputable section
universe u
namespace GLCFoundations.ApexFill
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open SpaceBridge (Out)
open Overlap (Chart seen cut)
open Matching (shrink)
open Neighborhood (Window)
open EndpointPath (I hold)
open PathExtension (endpoint)
open CoherentNerve.Span (clock)
open ChosenFiniteProducts (toUnit)
variable {K S P X Y : SSet.{u+1}} {d : K ⟶ S} {b y : ConeData d 0}
  {A : P.Subcomplex} {U V W : K.Subcomplex}


open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open ApexSplit (R pr sec entry enter port stageUnion G Label index tested applied)
open Spaces.Straight (EquivMap Hom)
variable {k : Type u} [Field k] {T : Ch k} {D : K ⟶ ambient k}

theorem cancel {L M N : SSet.{u}} [SSet.KanComplex M]
    (f : L ⟶ M) (g : M ⟶ N) (e : EquivMap g) (i : IsIso (f ≫ g)) : EquivMap f := by
  obtain ⟨v,s,_⟩ := e
  let t := inv (f ≫ g)
  have ft : f ≫ g ≫ t = 𝟙 _ := by rw [← assoc]; exact IsIso.hom_inv_id _
  have tg : (g ≫ t ≫ f) ≫ g = g := by
    rw [assoc,assoc,show t ≫ f ≫ g = 𝟙 _ from IsIso.inv_hom_id _,comp_id]
  refine ⟨g ≫ t,?_,?_⟩
  · rw [ft]; exact ⟨Spaces.Straight.fst _,rfl,rfl⟩
  have a := s.pre (g ≫ t ≫ f)
  rw [comp_id,← assoc (g ≫ t ≫ f),tg] at a
  rw [assoc]
  exact s.trans a.symm

variable {J : Type u} [SmallCategory J] [IsFiltered J] {g : shape J ⟶ ambient k}

theorem fromLeg (a : PerfectNerve.Good T) (i : J)
    (l : IsIso (FilteredField.leg (ApexSplit.strict g) i)) : EquivMap (enter T g i) := by
  let u : ApexSplit.union T g ⟶ (R T).obj (point (ApexSplit.strict g)) :=
    SpaceBridge.forward T (ApexSplit.strict g)
  have eq : port T g i ≫ u = (R T).map (FilteredField.leg (ApexSplit.strict g) i) :=
    SpaceBridge.square (ApexSplit.strict g) i
  have iu : IsIso (port T g i ≫ u) := by rw [eq];infer_instance
  obtain ⟨v,⟨H,b,c,_⟩,⟨G,h,e,_⟩⟩ := SpaceBridge.based (ApexSplit.strict g) a
  have ep := cancel _ _ (show EquivMap u from
    ⟨SimplicialModule.underlyingMap v,⟨H,b,c⟩,⟨G,h,e⟩⟩) iu
  have er : EquivMap ((R T).map (pr (Wide.stage g i))) := by
    refine ⟨(R T).map (sec _),ApexSplit.restore _ _,?_⟩
    rw [← Functor.map_comp,ApexSplit.retract,CategoryTheory.Functor.map_id]
    exact ⟨Spaces.Straight.fst _,rfl,rfl⟩
  exact er.comp ep


end GLCFoundations.ApexFill
