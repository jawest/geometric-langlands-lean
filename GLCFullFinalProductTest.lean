import GLCFullFinalProduct
import GLCFullFinalTest

/-! A filtered index with parallel arrows above every base step, and
a final inclusion which has no simplicial retraction. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
namespace GLCFoundations.FullFinal.TerminalRow.Check
open CoherentNerve Cocones FiniteSubcomplex DirectFinal
open FieldStages.Weights
open FilteredField (shape interval nerveDiagram)
open FiberCone.Cospan (line)
open Test (Index large)
open Envelope (index)
open scoped FieldStages.Weights ZeroObject Classical
attribute [local instance high] Preorder.smallCategory
attribute [local instance] Test.filtered Test.full Test.final

def value : Bool → Ch ℚ
  | false => line
  | true => 0

abbrev Factor := InducedCategory (Ch ℚ) value
abbrev live : Factor := false
abbrev endPt : Factor := true

def finalPoint : IsTerminal endPt :=
  IsTerminal.ofUniqueHom (fun x => (0 : value x ⟶ (0 : Ch ℚ)))
    (fun _ _ => (Limits.isZero_zero (Ch ℚ)).eq_of_tgt _ _)

instance : IsFiltered Factor where
  nonempty := ⟨endPt⟩
  cocone_objs _ _ := ⟨endPt,finalPoint.from _,finalPoint.from _,trivial⟩
  cocone_maps _ _ _ _ := ⟨endPt,finalPoint.from _,finalPoint.hom_ext _ _⟩

abbrev Site := Index × Factor
theorem filteredSite : IsFiltered Site := by infer_instance

def step {p q : Index} (u : p ⟶ q) (f : line ⟶ line) :
    ((p,live) : Site) ⟶ (q,live) := (u,f)

def kill (q : Index) : ((q,live) : Site) ⟶ (q,endPt) := (𝟙 q,finalPoint.from _)

theorem sign : -(𝟙 line) ≠ 𝟙 line := by
  intro h
  let e := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
  have g := congrArg (fun f : line ⟶ line => (e.inv ≫ f.f 0 ≫ e.hom).hom (1 : ℚ)) h
  simp at g
  norm_num at g

variable {p q : Index} (u : p ⟶ q)

theorem parallel :
    step u (-(𝟙 line)) ≠ step u (𝟙 line) ∧
    step u (-(𝟙 line)) ≫ kill q = step u (𝟙 line) ≫ kill q :=
  ⟨fun h => sign (congrArg Prod.snd h),Prod.ext rfl (finalPoint.hom_ext _ _)⟩

abbrev observe : shape Site ⟶ ambient ℚ :=
  nerveDiagram (CategoryTheory.Prod.snd Index Factor ⋙ inducedFunctor value)

theorem reads (f : line ⟶ line) :
    observe.app _ (interval (step u f)) = edge f := by
  change strict (ComposableArrows.mk₁ (step u f) ⋙ _) = strict (ComposableArrows.mk₁ _)
  apply congrArg strict
  exact ComposableArrows.ext₁ rfl rfl (by simp only [eqToHom_refl,id_comp,comp_id];rfl)

/-- Even the rational coherent nerve distinguishes the two edges. -/
theorem observed :
    observe.app _ (interval (step u (-(𝟙 line)))) ≠
    observe.app _ (interval (step u (𝟙 line))) := by
  rw [reads,reads]
  exact fun e => sign (edge_injective e)

/-- The object-only reconstruction used by DirectFinal.recover
would require parallel arrows to be equal. It fails already at n = 1. -/
theorem noDecode (d : (Fin 2 → Site) → (shape Site) _⦋1⦌)
    (h : ∀ f : line ⟶ line,
      d (interval (step u f)).down.obj = interval (step u f)) : False :=
  observed u (congrArg (observe.app _) ((h (-(𝟙 line))).symm.trans (h (𝟙 line))))

abbrev lastRow := row Index endPt
abbrev entry := index Test.row ≫ lastRow

theorem finalRow : FinalSections entry := through finalPoint (ofFinal Test.row)

theorem noBack (r : shape Site ⟶ shape large) (h : entry ≫ r = 𝟙 _) : False :=
  Test.noRetraction (lastRow ≫ r) h

theorem noCountable (c : ℕ → Site) :
    ¬ ∀ x : Site, ∃ n, Nonempty (x ⟶ c n) := by
  intro h
  apply FiniteSupport.no_countable_cofinal (fun n => (c n).1.2)
  intro s
  obtain ⟨n,⟨g⟩⟩ := h (Test.topRow s,endPt)
  exact ⟨n,(leOfHom g.1).2⟩

abbrev inclusion := Test.row.monotone.functor ⋙ CategoryTheory.Prod.sectL Index endPt

theorem ordinaryInclusion : inclusion.Full ∧ inclusion.Final := by
  letI := (ordinary finalPoint Index).1
  letI := (ordinary finalPoint Index).2
  unfold inclusion
  exact ⟨inferInstance,inferInstance⟩

theorem actual : SSet.uliftFunctor.{1}.map (nerveMap inclusion) = entry := rfl

/-- No thinness or factorization assumption is imposed on the diagram.
Detection also holds for diagrams separating all the parallel pairs. -/
theorem criterion {S : SSet.{1}} [SSet.Quasicategory S] (d : shape Site ⟶ S)
    (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (entry ≫ d) ((restrict entry rfl).app _ x) :=
  detectSections finalRow rfl x

theorem observedCriterion (x : ConeData observe 0) :
    IsColimitVertex observe x ↔
      IsColimitVertex (entry ≫ observe) ((restrict entry rfl).app _ x) := by
  letI : SSet.Quasicategory (ambient ℚ) := mappingNerve_quasicategory ℚ
  exact criterion observe x

/-- This application uses the first projection. It is separate from
the preceding test distinguishing the two parallel arrows. -/
abbrev lifted := forget Index Factor ≫ Test.changed 1

theorem agrees : entry ≫ lifted = index Test.row ≫ Test.exampleAt 1 :=
  Test.agrees 1

theorem signed (s : Test.Stage) (h : 3 ≤ s.card) (v : ComposableArrows (Ch ℚ) 2) :
    (entry ≫ lifted).app _ (Test.shared s h) ≠ strict v :=
  (Test.signed s h).2.2 v

theorem transport :
    ∃ (x : ConeData (Test.exampleAt 1) 0) (y : ConeData lifted 0),
      IsColimitVertex (Test.exampleAt 1) x ∧ y.tip = x.tip ∧
      (restrict _ agrees).app _ y = (restrict (index Test.row) rfl).app _ x ∧
      IsColimitVertex lifted y ∧ ∀ A : Ch ℚ, PerfectNerve.Good A →
        IsColimitVertex (lifted ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) y) := by
  letI : SSet.Quasicategory (ambient ℚ) := mappingNerve_quasicategory ℚ
  letI := Spaces.quasicategory.{0}
  obtain ⟨x,_,hx,h⟩ := Test.original 1
  obtain ⟨m,z,t,v⟩ := FullFinal.compare (d := Test.exampleAt 1) (e := lifted)
    (ofFinal Test.row) finalRow agrees
  exact ⟨x,m.app _ x,hx,congrFun (NatTrans.congr_app t _) x,congrFun (NatTrans.congr_app z _) x,
    (v x).1.mpr hx,fun A a => ((v x).2 _).mpr (h A a)⟩

end GLCFoundations.FullFinal.TerminalRow.Check
