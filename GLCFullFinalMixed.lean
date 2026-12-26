import GLCFullFinalDecoration

/-! Simultaneous detection of parallel arrows and signed triangles,
with one universal cocone preserved by all perfect probes. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.TerminalRow.Mixed
open CoherentNerve Cocones FieldStages.Weights FiniteSubcomplex DirectFinal
open scoped FieldStages.Weights Classical
open Check (Site step kill entry lastRow endPt)
open FiberCone.Cospan (line)
open Test (Index)
open Envelope (index)
open FilteredField (shape interval)
open Square.Rational (N)
attribute [local instance high] Preorder.smallCategory
attribute [local instance] Test.filtered Test.full Test.final

/-- Extend a given cocone without changing its apex or its terminal-row
restriction. The same extension works for every perfect probe. -/
theorem preserved {D : shape Index ⟶ N} {x : ConeData D 0} (hx : IsColimitVertex D x)
    (hp : ∀ A : Ch ℚ, PerfectNerve.Good A →
      IsColimitVertex (D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x)) :
    ∃ y : ConeData (enhanced D) 0, y.tip = x.tip ∧
      (restrict _ (erase D)).app _ y = x ∧
      IsColimitVertex (enhanced D) y ∧ ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (enhanced D ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) y) := by
  letI : SSet.Quasicategory (ambient ℚ) := mappingNerve_quasicategory ℚ
  letI := Spaces.quasicategory.{0}
  have a : FinalSections (𝟙 (shape Index)) := by
    intro E p h f e
    exact ⟨f,rfl,e⟩
  obtain ⟨m,r,t,b⟩ := FullFinal.compare (d := D) (e := enhanced D) a
    (sections Check.finalPoint Index) (erase D)
  exact ⟨m.app _ x,congrFun (NatTrans.congr_app t _) x,congrFun (NatTrans.congr_app r _) x,
    (b x).1.mpr hx,fun A g => ((b x).2 _).mpr (hp A g)⟩

abbrev both := enhanced (Test.changed 1)

theorem agrees : entry ≫ both = index Test.row ≫ Test.exampleAt 1 := by
  change index Test.row ≫ lastRow ≫ enhanced (Test.changed 1) = _
  rw [erase,Test.agrees]

theorem visible (s : Test.Stage) (h : 3 ≤ s.card) (v : ComposableArrows (Ch ℚ) 2) :
    (entry ≫ both).app _ (Test.shared s h) ≠ strict v := by
  rw [agrees,← Test.agrees]
  exact (Test.signed s h).2.2 v

theorem signed {p q : Index} (u : p ⟶ q) :
    both.app _ (interval (step u (-(𝟙 line)))) ≠ both.app _ (interval (step u (𝟙 line))) ∧
    step u (-(𝟙 line)) ≫ kill q = step u (𝟙 line) ≫ kill q :=
  ⟨fun e => Check.sign (separates (Test.changed 1) u e), (Check.parallel u).2⟩

theorem colimit :
    ∃ y : ConeData both 0, y.tip = (FiniteSupport.cone FiniteSupport.Rational.copies).tip ∧
      IsColimitVertex both y ∧ ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (both ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) y) := by
  obtain ⟨_,x,_,t,_,h,g⟩ := Test.transfer 1
  obtain ⟨y,v,_,a,b⟩ := preserved h (fun A l => (g A l).2)
  exact ⟨y,v.trans t,a,b⟩

end GLCFoundations.FullFinal.TerminalRow.Mixed
