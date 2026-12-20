import GLCNeighborhoodWide
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Neighborhood
open scoped Classical
open CoherentNerve CoherentNerve.Cocones FilteredField
open Rungs (Cell Core FiniteCones hull)
variable {K L P : SSet.{u+1}} {n m : ℕ} {A B : K.Subcomplex}

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)

/-- Simultaneous exact factorization over countably many countable
parameter shapes, with no common dimension bound. -/
theorem together [SSet.Quasicategory K] (h : coneCondition K)
    {J : Type*} [Countable J] (L : J → SSet.{u+1}) (q : ∀ j, Countable (Core (L j)))
    (f : ∀ j, L j ⟶ K) :
    ∃ W : Window K, ∀ j, ∃ g : L j ⟶ (W.val : SSet), g ≫ W.val.ι = f j := by
  choose a g e using fun j => factor h (q j) (f j)
  obtain ⟨W,p⟩ := upper h a
  exact ⟨W,fun j => ⟨g j ≫ inc (show (a j).val ≤ W.val from p j),e j⟩⟩

/-- Each window separately supports the full RayCone test. -/
theorem local_test (W : Window K) (k : Type u) [Field k] :
    ∃ R : Rungs.Resolution (W.val : SSet), ∀ d : K ⟶ ambient k,
      let D := W.val.ι ≫ d
      IsColimitVertex D (RayCone.colimitCone R D) ∧
      ∀ A : Ch k, PerfectNerve.Good A → RayCone.Tests R D (RayCone.colimitCone R D) A := by
  letI := W.property.2.1
  obtain ⟨R,p⟩ := RayCone.simultaneous k W.property.1 (window_cones W)
  exact ⟨R,fun d => ⟨(p (W.val.ι ≫ d)).1,(p (W.val.ι ≫ d)).2.2.2⟩⟩

namespace Example
open RayCone.Example (sheet cell signed testedDiagram)
open FiberCone.Cospan (line)

theorem uncountable : ¬ Countable (Core wide) := by
  intro q
  letI := quasi
  obtain ⟨W,g,e⟩ := factor filtered q (𝟙 wide)
  obtain ⟨v,d⟩ := missing W
  have p : (g.app _ (labels v)).val = labels v :=
    congrFun (NatTrans.congr_app e _) (labels v)
  exact d (p ▸ (g.app _ (labels v)).property)

theorem no_sequence (a : ℕ → Window wide) :
    ¬ ∀ W : Window wide, ∃ j, W ≤ a j := by
  obtain ⟨v,_,h,W,e⟩ := escape a
  intro p
  obtain ⟨j,t⟩ := p W
  exact h j ((show W.val ≤ (a j).val from t) _ e)

abbrev diagram := atCoord 0 ≫ signed

def Separated (T : sheet ⟶ Spaces.nerve.{0}) : Prop :=
  (∀ i, Spaces.nerve.δ i (T.app _ (cell 1 1 0)) =
    Spaces.nerve.δ i (T.app _ (cell 2 0 1))) ∧
  T.app _ (cell 1 1 0) ≠ T.app _ (cell 2 0 1)

theorem tracks (W : Window wide) (g : sheet ⟶ (W.val : SSet)) (e : g ≫ W.val.ι = diagonal) :
    Separated (g ≫ W.val.ι ≫ diagram ≫ Spaces.toSpaces line) := by
  have t : diagonal ≫ atCoord 0 = 𝟙 sheet := rfl
  rw [← assoc g,e,diagram,assoc (atCoord 0),← assoc diagonal,t,id_comp]
  exact RayCone.Example.changed

/-- One window contains the entire diagonal sheet. The signed tracks
are still separated by the actual tested field-complex diagram on that
window. Even this window misses a nondegenerate triangle. -/
theorem regression :
    ∃ (W : Window wide) (g : sheet ⟶ (W.val : SSet)),
      g ≫ W.val.ι = diagonal ∧
      (∃ v, labels v ∉ W.val.obj (op ⦋2⦌)) ∧
      Separated (g ≫ W.val.ι ≫ diagram ≫ Spaces.toSpaces line) ∧
      ∃ x : ConeData (W.val.ι ≫ diagram) 0, IsColimitVertex _ x ∧
        IsColimitVertex _ (Spaces.applyCone (Spaces.toSpaces line) x) := by
  letI := quasi
  obtain ⟨W,g,e⟩ := factor filtered RayCone.Example.countable diagonal
  obtain ⟨R,p⟩ := local_test W ℚ
  obtain ⟨a,b⟩ := p diagram
  exact ⟨W,g,e,missing W,tracks W g e,RayCone.colimitCone R (W.val.ι ≫ diagram),
    a,(b line (FieldStages.Weights.Telescope.Compact.Example.line_good 0)).2.1⟩

end Example

end GLCFoundations.Neighborhood
