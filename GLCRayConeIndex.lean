import GLCRayConeField
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

namespace Example
open FilteredField
open Rungs.Example (marks token)

def Point := ULift.{1} (Fin 2 × Fin 2)
instance po : PartialOrder Point := by unfold Point; infer_instance
instance topPoint : OrderTop Point := by unfold Point; infer_instance
instance countPoint : Countable Point := by unfold Point; infer_instance
abbrev square : SSet.{1} := CategoryTheory.nerve Point
abbrev sheet : SSet.{1} := marks ⊗ square

def left : sheet ⟶ marks where
  app _ x := x.1
  naturality _ _ _ := rfl

def right : sheet ⟶ square where
  app _ x := x.2
  naturality _ _ _ := rfl

theorem quasi : SSet.Quasicategory sheet where
  hornFilling' n i f l r := by
    letI := Rungs.Example.quasi
    obtain ⟨a,p⟩ := SSet.Quasicategory.hornFilling l r (f ≫ left)
    obtain ⟨b,q⟩ := SSet.Quasicategory.hornFilling l r (f ≫ right)
    refine ⟨{app t x := (a.app t x,b.app t x)
             naturality := ?_},?_⟩
    · intro t s θ
      funext x
      exact Prod.ext (congrFun (a.naturality θ) x) (congrFun (b.naturality θ) x)
    apply NatTrans.ext
    funext t x
    exact Prod.ext (congrFun (NatTrans.congr_app p t) x) (congrFun (NatTrans.congr_app q t) x)

theorem countable : Countable (Rungs.Core sheet) := by
  letI := Rungs.cells_count Rungs.Example.countable
  letI sq (m : ℕ) : Countable (square _⦋m⦌) := by
    apply Function.Injective.countable (f:=fun x : square _⦋m⦌ => x.obj)
    intro a b e
    exact CategoryTheory.Functor.ext (congrFun e) (fun _ _ _ => Subsingleton.elim _ _)
  letI both (m : ℕ) : Countable (sheet _⦋m⦌) :=
    inferInstanceAs (Countable (marks _⦋m⦌ × square _⦋m⦌))
  unfold Rungs.Core
  infer_instance

abbrev word (a : square _⦋n⦌) : Patch Point n :=
  ⟨a,⊤,fun _ => homOfLE le_top,fun _ _ _ => Subsingleton.elim _ _⟩

def cap : EndCap (𝟙 square) where
  top := ComposableArrows.mk₀ ⊤
  add a := (word a).word
  head a := (word a).first
  tail a := (word a).tip_eq
  pull f a := (word a).pull_word f

def combine {P : SSet.{1}} (p : P ⟶ sheet) : EndCap p where
  top := ((Rungs.Example.cone (p ≫ left)).top,cap.top)
  add a := ((Rungs.Example.cone (p ≫ left)).add a,cap.add ((p ≫ right).app _ a))
  head a := Prod.ext ((Rungs.Example.cone (p ≫ left)).head a) (cap.head _)
  tail a := Prod.ext ((Rungs.Example.cone (p ≫ left)).tail a) (cap.tail _)
  pull := by
    intro n m θ a
    refine Prod.ext ((Rungs.Example.cone (p ≫ left)).pull θ a) ?_
    exact (congrArg (fun x => cap.add (n:=m) x)
      (congrFun ((p ≫ right).naturality θ.op) a)).trans (cap.pull θ _)

theorem cones : Rungs.FiniteCones sheet := fun _ p => ⟨combine p⟩

end Example

end GLCFoundations.RayCone
