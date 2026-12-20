import GLCJoinedRail
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section
universe u
namespace GLCFoundations.Spaces.Resolution
open scoped Classical
open CoherentNerve CoherentNerve.Cocones CoherentNerve.Cocones.Assembly FilteredField
open EndpointPath (I)
open PathExtension (endpoint)
variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {t r q : SimplexCategoryᵒᵖ}
  {P X Y : SSet.{u}} {i j l : Finset J}

open SpaceBridge (coneOf Out)
open scoped FieldStages.Weights
open FieldStages.Weights (Ch)
open ChosenFiniteProducts (toUnit)

theorem finite_subsets {c : Cocone D} (hc : IsColimit (forget.mapCocone c))
    (z : ∀ t, (all D).obj t → (D.obj ⊥).val.obj t) : IsColimitVertex _ (coneOf c) :=
  (transport c (projection D) (fun i => marked _ (local_fills D i))).mp (precursor hc z)

variable {L : Type u} [SmallCategory L] [IsFiltered L] {F : L ⥤ Kan.{u}}

/-- Start at any inhabited stage when there is one. When all are
empty, the masks used on the union have empty domain. -/
theorem origin_stage (F : L ⥤ Kan.{u}) :
    ∃ o, ∀ i t, (F.obj i).val.obj t → Nonempty ((F.obj o).val.obj t) := by
  by_cases b : ∃ i t, Nonempty ((F.obj i).val.obj t)
  · obtain ⟨o,t,⟨x⟩⟩ := b
    exact ⟨o, fun _ r _ => ⟨(F.obj o).val.map
      (SimplexCategory.const r.unop t.unop 0).op x⟩⟩
  obtain ⟨o⟩ := (IsFiltered.nonempty : Nonempty L)
  exact ⟨o,fun i t x => (b ⟨i,t,⟨x⟩⟩).elim⟩

/-- Any strict small filtered diagram of Kan complexes whose cocone is
colimiting on underlying simplicial sets. Targets in the universal
property can have arbitrary coherent tracks. -/
theorem filtered {c : Cocone F} (hc : IsColimit (forget.mapCocone c)) :
    IsColimitVertex _ (coneOf c) := by
  letI := quasicategory.{u}
  obtain ⟨o,v⟩ := origin_stage F
  have h : ReturnWindow.Extendible (o:=o) (fun _ _ => True) := fun i _ => ⟨i,𝟙 _,trivial⟩
  let N := ReturnWindow.net h
  apply (CommaFinal.detect N _ (coneOf c)).mpr
  have l : IsColimit (forget.mapCocone (c.whisker N)) :=
    (CategoryTheory.Functor.Final.isColimitWhiskerEquiv N (forget.mapCocone c)).symm hc
  apply finite_subsets (D:=N ⋙ F) (c:=c.whisker N) l
  intro t x
  exact (F.map (ReturnWindow.leg h ⊥)).app t
    (v (N.obj (tag x).atS) t (tag x).val).some

variable {k : Type u} [Field k] (A : Ch k) (Z : L ⥤ Ch k)

theorem ordinary : IsColimitVertex _ (coneOf (SpaceBridge.collected A Z)) :=
  filtered (c:=SpaceBridge.collected A Z) (SpaceBridge.ordinary A Z)

theorem outgoing (y : ConeData (SpaceBridge.diagram (Z ⋙ SpaceBridge.representable A)) 0) :
    Reflection.contracts (Out (coneOf (SpaceBridge.collected A Z)) y) :=
  (ordinary A Z).2 y

theorem relative {K S M : SSet.{u+1}} {d : K ⟶ S} {b : ConeData d 0}
    (hb : IsColimitVertex d b) (y : ConeData d 0)
    (B : M.Subcomplex) (a : (B:SSet) ⟶ Out b y) :
    ∃ g : M ⟶ Out b y, B.ι ≫ g = a := by
  let p := toUnit (Out b y)
  let w : Part p (toUnit M) := {
    dom := B
    val := fun {t} x h => a.app t ⟨x,h⟩
    nat := fun φ x h => congrFun (a.naturality φ) ⟨x,h⟩
    lies := fun _ _ => rfl }
  obtain ⟨g,_,e⟩ := w.extend ((ApexFill.boundaries hb y).solves _)
  exact ⟨g,by apply NatTrans.ext; funext t x; exact e t _ x.property⟩

variable {Z A}

/-- The given field cocone can carry arbitrary higher cells.
Only the diagram before adjoining its tip is required to be strict. -/
theorem perfect {x : ConeData (nerveDiagram Z) 0}
    (hx : IsColimitVertex _ x) (a : PerfectNerve.Good A) :
    IsColimitVertex _ (applyCone (toSpaces A) x) :=
  (RightExact.residual_iff x ((Wide.field_iff x).mp hx) a).mpr (outgoing A Z)

theorem canonical_perfect (a : PerfectNerve.Good A) :
    IsColimitVertex _ (SpaceBridge.actual A Z) :=
  (SpaceBridge.criterion Z a).mpr (ordinary A Z)

end GLCFoundations.Spaces.Resolution
