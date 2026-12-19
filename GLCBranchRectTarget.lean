import GLCBranchRectInput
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

local notation "N" => LinearPost.nerve k
open DoubleRect (turn)

theorem view_node (x : S _⦋3⦌) :
    (reindex S (SimplexCategory.δ (0 : Fin 3))).app (op ⦋0⦌) x = S.δ 1 x ∧
    (reindex S (SimplexCategory.δ (1 : Fin 3))).app (op ⦋0⦌) x = S.δ 2 x := by
  constructor
  · change S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3))).op x = _
    rw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 3)) =
      SimplexCategory.δ (1 : Fin 4) from by ext i : 3; fin_cases i <;> rfl]; rfl
  change S.map (both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3))).op x = _
  rw [show both (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 3)) =
    SimplexCategory.δ (2 : Fin 4) from by ext i : 3; fin_cases i <;> rfl]; rfl

def Matches (F : K J ⟶ mixed S 1) (l r : S _⦋2⦌) (f : J → S _⦋3⦌) : Prop :=
  F.app (op ⦋0⦌) (node zero _) = l ∧ F.app (op ⦋0⦌) (node one _) = r ∧
    ∀ i, F.app _ (generator i) = f i

namespace Steps
variable {d : K.{u+1} J ⟶ LinearPost.nerve k} {c : ConeData d 1} (p : Steps (input c))

theorem target_comparison :
    ∃ F : K J ⟶ mixed N 2, (∀ i, F.app _ (generator i) = p.target i) ∧
      F.app (op ⦋0⦌) (node zero _) = turn (input c).left ∧
      F.app (op ⦋0⦌) (node one _) = turn (input c).right ∧
      F ≫ reindex N (SimplexCategory.δ (0 : Fin 3)) = c.cells ∧
      Matches (F ≫ reindex N (SimplexCategory.δ (1 : Fin 3)))
        (triangle p.a p.h) (triangle p.g p.h) p.middle := by
  obtain ⟨F,l,r,h⟩ := assemble_edges (S:=mixed N 2) (turn (input c).left)
    (turn (input c).right) p.target (fun i => (EqualRect.far 0 _).trans (p.t0 i))
      (fun i => (EqualRect.far 1 _).trans (p.t1 i))
  let R (i : Fin 3) := reindex N (SimplexCategory.δ i)
  refine ⟨F,h,l,r,detect (fun a => ?_) (fun i => ?_),?_,?_,fun i => ?_⟩
  · cases a
    · exact (congrArg ((R 0).app (op ⦋0⦌)) l).trans
        ((view_node _).1.trans (bridge_faces _).2.1)
    exact (congrArg ((R 0).app (op ⦋0⦌)) r).trans
      ((view_node _).1.trans (bridge_faces _).2.1)
  · exact (congrArg ((R 0).app (op ⦋1⦌)) (h i)).trans ((EqualRect.view _).1.trans (p.t2 i))
  · exact (congrArg ((R 1).app (op ⦋0⦌)) l).trans
      ((view_node _).2.trans ((bridge_faces _).2.2.1.trans p.left))
  · exact (congrArg ((R 1).app (op ⦋0⦌)) r).trans
      ((view_node _).2.trans ((bridge_faces _).2.2.1.trans p.right))
  exact (congrArg ((R 1).app (op ⦋1⦌)) (h i)).trans ((EqualRect.view _).2.trans (p.t3 i))

end Steps

end GLCFoundations.BranchRect
