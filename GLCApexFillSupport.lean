import GLCApexFillPort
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

/-- Purely algebraic support test. A cofinal set of windows already
sees the entire graded colimit, with no kernel there. Transition maps
between arbitrary windows need not be injective. -/
def Supported {J : Type u} [SmallCategory J] [IsFiltered J] (g : shape J ⟶ ambient k) :=
  ∀ i : J, ∃ j : J, Nonempty (i ⟶ j) ∧ IsIso (FilteredField.leg (ApexSplit.strict g) j)

variable [Small.{u} (Rungs.Cell K)] [SSet.Quasicategory K] (h : Neighborhood.coneCondition K)
  {q : ConeData (ApexNet.comparison D).apex 0} {z : ApexGlue.Joined (ApexNet.comparison D) q}
  {e : ConeData (tested T D) 1}

omit [SSet.Quasicategory K] in
theorem localRule (a : PerfectNerve.Good T) (m : ApexSplit.Tiles T z e)
    (i : Label K) (l : EquivMap (enter T (G D) i)) :
    IsColimitVertex _ (seen (index K i).val ((under (tested T D)).δ 0 e)) := by
  letI := Spaces.quasicategory.{u}
  obtain ⟨f,s,t,r⟩ := ApexSplit.long m i
  obtain ⟨v,p,w⟩ := l
  have x : Cylinder.Witness Spaces.nerve f.tip := by
    rw [r]
    exact ApexSplit.witness (entry T (G D) i) v p w
  have h₀ := SpaceBridge.initial_iff (target _) (Assembly.target_lifts _) f x
  rw [s,t] at h₀
  exact h₀.mp (ApexNet.preserved D T a _)

include h in
theorem simultaneous (a : PerfectNerve.Good T) (m : ApexSplit.Tiles T z e)
    (l : letI := ApexSplit.filtered (ApexSplit.bounds h); Supported (G D))
    (y : ConeData (tested T D) 0) :
    Nonempty (Rule (WindowGlue.localMaps ((under (tested T D)).δ 0 e) y).sections) := by
  letI := Spaces.quasicategory.{u}
  letI := ApexSplit.filtered (ApexSplit.bounds h)
  apply directed h
  intro i
  obtain ⟨j,⟨f⟩,v⟩ := l ((index K).symm i)
  have p : index K ((index K).symm i) ≤ index K j := (show (index K).symm i ≤ j from leOfHom f)
  rw [Equiv.apply_symm_apply] at p
  exact ⟨index K j,p,localRule a m j (fromLeg a j v)⟩

include h in
theorem preserves (a : PerfectNerve.Good T)
    (l : letI := ApexSplit.filtered (ApexSplit.bounds h); Supported (G D)) :
    ∃ b : ConeData D 0, IsColimitVertex D b ∧
      IsColimitVertex (tested T D) (Spaces.applyCone (Spaces.toSpaces T) b) := by
  obtain ⟨_,z,_,_,hz,_,_,m,r⟩ := ApexSplit.assembly h D a
  exact ⟨z.cone,hz,r.mpr fun y => (simultaneous h a m l y).some.contracts⟩


end GLCFoundations.ApexFill
