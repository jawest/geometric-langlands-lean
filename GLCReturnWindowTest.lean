import GLCReturnWindowExample
import GLCReturnWindowField
import GLCWindowColimit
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


theorem preserves {I : Type u} {F : I → Ch k} {L : J ⥤ Finset I} {Q : J → Prop}
    (a : SplitOn L F d Q) {x : ConeData d 0} (b : IsColimitVertex d x)
    (A : Ch k) (p : PerfectNerve.Good A) :
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) := by
  obtain ⟨_,e,_,h⟩ := splitColimit a
  exact FiniteSubcomplex.Envelope.transfer (Spaces.toSpaces A) e b (h A p)

namespace Branch
open Mode
open Telescope.Idem.Rational (cube plane)
open FiniteSupport.Rational (copies whole moving)
open SignedSpan.Rational (line)

abbrev flat := system ((CategoryTheory.Functor.const (Finset (Set ℕ))).obj plane) cube

theorem returns : Extendible (o:=((∅,bare) : Index)) (fun _ f => QuasiIso (flat.map f)) := by
  rintro ⟨s,i⟩ f
  refine ⟨(s,bare),(𝟙 _,drop _ _),?_⟩
  change QuasiIso (𝟙 plane)
  infer_instance

/-- At arbitrarily large labels a parallel pair acts differently in H⁰,
then becomes equal after a further transition. -/
theorem recurs (D : Finset (Set ℕ) ⥤ Ch ℚ) (x : Index) :
    ∃ y z : Index, Nonempty (x ⟶ y) ∧ ∃ e : y ⟶ y, ∃ p : y ⟶ z,
      e ≠ 𝟙 _ ∧ e ≫ p = 𝟙 _ ≫ p ∧ ¬ QuasiIso ((system D cube).map e) := by
  refine ⟨(x.1,extra),(x.1,bare),⟨(𝟙 _,drop _ _)⟩,erase x.1,(𝟙 _,drop _ _),
    ?_,?_,noniso D x.1⟩
  · intro a
    apply noniso D x.1
    rw [a,CategoryTheory.Functor.map_id]
    infer_instance
  rw [id_comp]
  apply Prod.ext
  · exact Subsingleton.elim _ _
  exact reset _ _

theorem absoluteControl :
    ∃ x : ConeData (nerveDiagram flat) 0, IsColimitVertex _ x ∧ ∀ A : Ch ℚ,
      IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) x) :=
  ordinary (D:=flat) returns

theorem growthControl (A : Ch ℚ) (p : PerfectNerve.Good A) :
    IsColimitVertex _ (canonical growth) ∧
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces A) (canonical growth)) :=
  ⟨Windows.coherent_colimit growth,preserves visible (Windows.coherent_colimit growth) A p⟩

/-- No sequence covers the index. Even after projecting the extra
summands away, some nondegenerate edge evades all its supports. -/
theorem regression (c : ℕ → Index) :
    (¬ ∀ x, ∃ n, Nonempty (x ⟶ c n)) ∧
    IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces line) (canonical growth)) ∧
    ∃ j : Set ℕ, (¬ ∃ x, whole.σ 0 x = moving j) ∧
      (∃ x, (FiniteSupport.put copies line {j}).app (op ⦋1⦌) x = moving j) ∧
      ∀ n, ¬ ∃ x, (FiniteSupport.put copies line (c n).1).app (op ⦋1⦌) x = moving j := by
  obtain ⟨p,h⟩ := FiniteSupport.Rational.regression (fun n => (c n).1)
  exact ⟨large c,(growthControl line p).2,h⟩

def prune (x : Index) : x ⟶ (x.1,bare) := (𝟙 _,drop _ _)

def collapse : Cocone growth where
  pt := ∐ copies
  ι := {
    app x := growth.map (prune x) ≫ FiniteSupport.inc copies x.1
    naturality := by
      intro x y f
      let r : ((x.1,bare) : Index) ⟶ (y.1,bare) := (f.1,drop _ _)
      have e : f ≫ prune y = prune x ≫ r := by
        apply Prod.ext
        · exact Subsingleton.elim _ _
        exact (reset f.2 bare).trans (reset (drop x.2 bare) bare).symm
      rw [← assoc,← growth.map_comp,e,growth.map_comp,assoc]
      change growth.map (prune x) ≫ (FieldStages.diagram copies).map f.1 ≫
          (FiniteSupport.coc copies).ι.app y.1 =
        (growth.map (prune x) ≫ FiniteSupport.inc copies x.1) ≫ 𝟙 _
      rw [(FiniteSupport.coc copies).w,comp_id] }

open FiniteSupport (functor)
abbrev trace := (functor line).map (colimit.desc growth collapse)
abbrev atLabel (x : Index) := (functor line).map (FilteredField.leg growth x)

theorem collapse_leg (x : Index) :
    atLabel x ≫ trace = (functor line).map (growth.map (prune x)) ≫
      FiniteSupport.put copies line x.1 := by
  unfold atLabel trace FilteredField.leg FiniteSupport.put
  rw [← CategoryTheory.Functor.map_comp,colimit.ι_desc,← CategoryTheory.Functor.map_comp]
  rfl

/-- The missed edge is in the mapping object at the actual ordinary
colimit, using the very legs of the canonical coherent cocone. -/
theorem missed (c : ℕ → Index) :
    ∃ (j : Set ℕ) (y : ((functor line).obj (colimit growth)) _⦋1⦌),
      trace.app (op ⦋1⦌) y = moving j ∧
      (¬ ∃ z, ((functor line).obj (colimit growth)).σ 0 z = y) ∧
      (∃ x, (atLabel ({j},bare)).app (op ⦋1⦌) x = y) ∧
      ∀ n, ¬ ∃ x, (atLabel (c n)).app (op ⦋1⦌) x = y := by
  obtain ⟨_,_,j,h,⟨v,a⟩,m⟩ := regression c
  let i : Index := ({j},bare)
  let y := (atLabel i).app (op ⦋1⦌) v
  have e : trace.app (op ⦋1⦌) y = moving j := by
    change (atLabel i ≫ trace).app (op ⦋1⦌) v = _
    rw [collapse_leg]
    have r : growth.map (prune i) = 𝟙 _ := (FieldStages.diagram copies).map_id _
    rw [r,CategoryTheory.Functor.map_id,id_comp]
    exact a
  refine ⟨j,y,e,?_,⟨v,rfl⟩,?_⟩
  · rintro ⟨z,l⟩
    apply h
    refine ⟨trace.app _ z,?_⟩
    rw [← l] at e
    exact (congrFun (trace.naturality (SimplexCategory.σ 0).op) z).symm.trans e
  rintro n ⟨u,r⟩
  apply m n
  refine ⟨((functor line).map (growth.map (prune (c n)))).app _ u,?_⟩
  change ((functor line).map (growth.map (prune (c n))) ≫
    FiniteSupport.put copies line (c n).1).app (op ⦋1⦌) u = _
  rw [← collapse_leg]
  change trace.app _ ((atLabel (c n)).app (op ⦋1⦌) u) = _
  rw [r,e]

end Branch

end GLCFoundations.ReturnWindow
