import GLCReturnWindowAbsolute
import GLCEnvelopePerfect
import GLCDirectInitial
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.ReturnWindow
open scoped Classical
open Ladder (ArrowCode tag)
open Ladder.Window (nodes src dst)
open CoherentNerve CoherentNerve.Cocones FilteredField
open CommaFinal (act)
open Cylinder (Witness)
variable {J : Type u} [SmallCategory J] {o : J} {S T : SSet.{u+1}}

open scoped FieldStages.Weights
open FieldStages.Weights
open SimplicialCategory HomologicalComplex
variable {k : Type u} [Field k] [IsFiltered J] {d : shape J ⟶ ambient k}

variable {I : Type u} (L : J ⥤ Finset I) (F : I → Ch k)

/-- A class of objects visible above every object, a monotone finite
support assignment covering every finite set, and the restriction on
flags of visible objects. No hypothesis on mixed or invisible flags. -/
structure SplitOn (d : shape J ⟶ ambient k) (Q : J → Prop) : Prop where
  above : ∀ i, ∃ j, Nonempty (i ⟶ j) ∧ Q j
  cover : ∀ s, ∃ i, s ≤ L.obj i
  flags : ∀ n (x : (shape J) _⦋n⦌), (∀ i, Q (x.down.obj i)) →
    d.app _ x = (act L ≫ FiniteSupport.strictDiagram F).app _ x

variable {L F} {Q : J → Prop}

theorem supportFinal (a : SplitOn L F d Q) : L.Final := by
  apply CategoryTheory.Functor.final_of_exists_of_isFiltered
  · intro s
    obtain ⟨i,e⟩ := a.cover s
    exact ⟨i,⟨homOfLE e⟩⟩
  intro s i f g
  exact ⟨i,𝟙 i,Subsingleton.elim _ _⟩

theorem select (a : SplitOn L F d Q) :
    ∃ (H : Batch J ⥤ J), H.Final ∧ (∀ s, Q (H.obj s)) ∧
      act H ≫ d = act (H ⋙ L) ≫ FiniteSupport.strictDiagram F := by
  obtain ⟨o⟩ := (IsFiltered.nonempty : Nonempty J)
  have h : Extendible (o:=o) (fun j _ => Q j) := by
    intro i _
    obtain ⟨j,⟨g⟩,e⟩ := a.above i
    exact ⟨j,g,e⟩
  refine ⟨net h,inferInstance,fun s => (build h s).marked,?_⟩
  apply NatTrans.ext
  funext t x
  exact a.flags t.unop.len ((act (net h)).app _ x)
    (fun i => (build h (x.down.obj i)).marked)

omit [IsFiltered J] in
theorem restricted (H : Batch J ⥤ J) [H.Final] [L.Final]
    (e : act H ≫ d = act (H ⋙ L) ≫ FiniteSupport.strictDiagram F) :
    ∃ y : ConeData (act H ≫ d) 0, IsColimitVertex _ y ∧
      y.tip = (FiniteSupport.cone F).tip ∧ ∀ A : Ch k, PerfectNerve.Good A →
        IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) y) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  rw [e]
  refine ⟨_,(CommaFinal.detect (H ⋙ L) _ _).mp (Direct.colimit F),rfl,fun A hA => ?_⟩
  exact (CommaFinal.detect (H ⋙ L) _ _).mp (Direct.preserved F A hA).2

set_option maxHeartbeats 1600000 in
theorem splitColimit (a : SplitOn L F d Q) :
    ∃ x : ConeData d 0, IsColimitVertex d x ∧ x.tip = (FiniteSupport.cone F).tip ∧
      ∀ A : Ch k, PerfectNerve.Good A →
        IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  letI := supportFinal a
  obtain ⟨H,h,_,e⟩ := select a
  letI := h
  obtain ⟨y,b,t,p⟩ := restricted (d:=d) (L:=L) (F:=F) H e
  obtain ⟨x,c,r,_⟩ := CommaFinal.realize H d y b
  refine ⟨x,c,r.trans t,fun A hA => (CommaFinal.detect H (d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)).mpr ?_⟩
  exact FiniteSubcomplex.Envelope.transfer (D:=act H ≫ d) (y:=(Cocones.restrict (act H) rfl).app _ x) (Spaces.toSpaces A) b
    ((CommaFinal.detect H d x).mp c) (p A hA)

end GLCFoundations.ReturnWindow
