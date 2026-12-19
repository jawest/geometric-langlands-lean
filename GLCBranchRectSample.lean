import GLCBranchRectResult
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.BranchRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {J : Type}
open WalkingParallelFamily (one zero)

namespace Sample
open EqualRect.Signed (g h B tile faces lifted distinguish ends loop)
open LinearPost.Signed (track track_injective coefficient trace moving)
open PairRect.Sample (arrowAt A)
local notation "N" => LinearPost.nerve ℚ

def family (r : J → Bool) (s : J → ℚ) : Input J N where
  left := triangle g h
  right := triangle g h
  seam := rfl
  cell i := tile (r i) (s i)
  shared0 _ := (faces _ _).1
  shared1 _ := (faces _ _).2.1

theorem paths (r : J → Bool) (s : J → ℚ) (i : J) :
    HEq (trianglePath ((N).δ 3 ((family r s).cell i))) (track (s i)) ∧
    HEq (trianglePath ((N).δ 2 ((family r s).cell i))) (lifted (s i)) ∧
    (N).δ 2 ((N).δ 3 ((family r s).cell i)) = edge (arrowAt (r i)) := by
  change HEq (trianglePath ((N).δ 3 (tile (r i) (s i)))) _ ∧
    HEq (trianglePath ((N).δ 2 (tile (r i) (s i)))) _ ∧
    (N).δ 2 ((N).δ 3 (tile (r i) (s i))) = _
  rw [(faces _ _).2.2.2,(faces _ _).2.2.1]
  exact ⟨heq_of_eq (trianglePath_withPath _ _ _ _),
    heq_of_eq (trianglePath_withPath _ _ _ _),(withPath_faces _ _ _ (ends _ _) _ (loop _).2).1⟩

theorem faithful {r : J → Bool} {s : J → ℚ} (h : Function.Injective s)
    {T : Input J N} (e : T = family r s) (p : Steps T) : Function.Injective p.j := by
  subst T
  intro i j v
  exact h (track_injective (eq_of_heq ((paths r s i).1.symm.trans
    ((p.remembers v).trans (paths r s j).1))))

def signs : Fin 3 → ℚ := ![1,-1,2]
def labels : Fin 3 → Bool := ![false,true,false]
abbrev tiles := family labels signs
abbrev original (i : Fin 3) := (N).δ 2 ((N).δ 3 (tiles.cell i))

theorem separates : Function.Injective signs := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

theorem control : original 0 = original 2 ∧ original 0 ≠ original 1 ∧
    Function.Injective (lifted ∘ signs) ∧
    ∀ i, coefficient (signs i) = signs i ∧ ¬ ∃ x, (hom A B).σ 0 x = track (signs i) := by
  have e (i : Fin 3) : original i = edge (arrowAt (labels i)) := (paths labels signs i).2.2
  rw [e,e,e]
  exact ⟨rfl,fun v => PairRect.Sample.nontrivial (edge_injective v),distinguish.comp separates,
    fun i => ⟨trace _,moving (by fin_cases i <;> decide)⟩⟩

end Sample

end GLCFoundations.BranchRect
