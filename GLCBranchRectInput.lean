import GLCBranchRectEdges
import GLCBranchRectBuild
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

theorem tip_node (x : S _⦋2⦌) :
    (apex S 1).app (op ⦋0⦌) x = S.δ 0 x := by
  change S.map (Cocones.back 0 1).op x = _
  rw [show Cocones.back 0 1 = SimplexCategory.δ (0 : Fin 3) from by
    ext i : 3;fin_cases i <;> rfl];rfl

theorem tails (F : K J ⟶ mixed S 1) (b : S _⦋1⦌)
    (e : ∀ a, S.δ 0 (F.app (op ⦋0⦌) (node a _)) = b) :
    F ≫ apex S 1 = Cocones.fixed _ b := by
  have h (a : WalkingParallelFamily J) :
      (F ≫ apex S 1).app (op ⦋0⦌) (node a _) = b := (tip_node _).trans (e a)
  exact detect h (fun i => (vertices (F ≫ apex S 1) i).1.trans (h one))

variable {d : K J ⟶ S}

theorem node_tip (c : ConeData d 1) (a : WalkingParallelFamily J) :
    S.δ 0 (c.cells.app (op ⦋0⦌) (node a _)) = c.tip :=
  (tip_node _).symm.trans (congrFun (NatTrans.congr_app c.tail _) (node a _))

def input (c : ConeData d 1) : Input J S where
  left := c.cells.app (op ⦋0⦌) (node zero _)
  right := c.cells.app (op ⦋0⦌) (node one _)
  cell i := c.cells.app _ (generator i)
  shared0 i := (EqualRect.face 0 _).symm.trans (vertices c.cells i).1
  shared1 i := (EqualRect.face 1 _).symm.trans (vertices c.cells i).2
  seam := (node_tip c zero).trans (node_tip c one).symm

theorem realize (T : Input J S) :
    ∃ (d : K J ⟶ S) (c : ConeData d 1), input c = T := by
  obtain ⟨F,l,r,f⟩ := assemble_edges (S:=mixed S 1) T.left T.right T.cell
    (fun i => (EqualRect.face 0 _).trans (T.shared0 i))
    (fun i => (EqualRect.face 1 _).trans (T.shared1 i))
  have h := tails F (S.δ 0 T.right) (by
    intro a
    cases a
    · exact (congrArg (S.δ 0) l).trans T.seam
    exact congrArg (S.δ 0) r)
  refine ⟨F ≫ diagram S 1,⟨S.δ 0 T.right,F,rfl,h⟩,?_⟩
  have eq : ∀ x y : Input J S, x.right = y.right → x.left = y.left → x.cell = y.cell → x = y := by
    rintro ⟨_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_⟩
    simp only
    rintro rfl rfl rfl
    rfl
  exact eq _ _ r l (funext f)

end GLCFoundations.BranchRect
