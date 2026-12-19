import GLCRungsTriangles
import GLCRungsJoin
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.Rungs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FilteredField
open FieldStages.Weights.Telescope (naturals inclusion generator spine_ext assemble_gen)
variable {K S : SSet.{u+1}} {n m l : ℕ}

namespace Example

/-- Both 2-cells are eventually contained in one and the same stage.
The stage cap has to extend them to two distinct tetrahedra while
agreeing on all three lateral triangles. -/
theorem tetrahedra (R : Resolution marks) :
    ∃ (j : ℕ) (a b : (R.T.dom j : SSet) _⦋2⦌),
      a.val = (blank marks).app _ (token 1) ∧ b.val = (blank marks).app _ (token 2) ∧
      (R.c j).add a ≠ (R.c j).add b ∧
      ∀ i : Fin 3, (R.T.dom j : SSet).δ i.castSucc ((R.c j).add a) =
        (R.T.dom j : SSet).δ i.castSucc ((R.c j).add b) := by
  obtain ⟨l,p⟩ := R.T.exhaust _ ((blank marks).app _ (token 1))
  obtain ⟨r,q⟩ := R.T.exhaust _ ((blank marks).app _ (token 2))
  let j := max l r
  let a : (R.T.dom j : SSet) _⦋2⦌ := ⟨_,R.T.mono (le_max_left l r) _ p⟩
  let b : (R.T.dom j : SSet) _⦋2⦌ := ⟨_,R.T.mono (le_max_right l r) _ q⟩
  let c := R.c j
  refine ⟨j,a,b,rfl,rfl,?_,?_⟩
  · intro e
    have t : a = b := (c.head a).symm.trans
      ((congrArg ((R.T.dom j : SSet).map (Right.initial 2).op) e).trans (c.head b))
    exact distinct (congrArg (fun x => x.val.1) t)
  intro i
  have f : (R.T.dom j : SSet).δ i a = (R.T.dom j : SSet).δ i b := by
    apply Subtype.ext
    exact Prod.ext ((empty_edge 1 i).trans (empty_edge 2 i).symm) rfl
  have g (x : (R.T.dom j : SSet) _⦋2⦌) :
      c.add ((R.T.dom j : SSet).δ i x) =
        (R.T.dom j : SSet).δ i.castSucc (c.add x) := by
    have t := c.pull (SimplexCategory.δ i) x
    rw [Lifting.extend_face] at t
    exact t
  exact (g a).symm.trans ((congrArg (fun x => c.add (n:=1) x) f).trans (g b))

theorem resolves : Nonempty (Resolution marks) := by
  letI := quasi
  exact resolution filtered countable

theorem regression :
    token 1 ∈ marks.nonDegenerate 2 ∧ token 2 ∈ marks.nonDegenerate 2 ∧
    (∀ i, marks.δ i (token 1) = marks.δ i (token 2)) ∧
    ∃ a : naturals ⟶ marks, ∀ {S : SSet.{1}} [SSet.Quasicategory S]
      (d : marks ⟶ S) (x : ConeData d 0),
      IsColimitVertex d x ↔ IsColimitVertex (a ≫ d) ((Cocones.restrict a rfl).app _ x) := by
  obtain ⟨R⟩ := resolves
  exact ⟨nondegenerate 1 (by decide),nondegenerate 2 (by decide),
    fun i => (empty_edge 1 i).trans (empty_edge 2 i).symm,
    R.ray,fun d x => R.initial_iff d x⟩

end Example

end GLCFoundations.Rungs
