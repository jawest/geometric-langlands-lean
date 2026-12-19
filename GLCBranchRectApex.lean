import GLCBranchRectTarget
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

theorem tip_two (x : S _⦋3⦌) :
    (apex S 2).app (op ⦋0⦌) x = S.δ 0 x := by
  change S.map (Cocones.back 0 2).op x = _
  rw [show Cocones.back 0 2 = SimplexCategory.δ (0 : Fin 4) from by
    ext i : 3;fin_cases i <;> rfl];rfl

theorem first_tail {d : K.{u+1} J ⟶ LinearPost.nerve k} {c : ConeData d 1}
    {F : K J ⟶ mixed N 2} (l : F.app (op ⦋0⦌) (node zero _) = turn (input c).left)
    (r : F.app (op ⦋0⦌) (node one _) = turn (input c).right) :
    F ≫ apex N 2 = Cocones.fixed _ (PairRect.corner c.tip) := by
  have h (a : WalkingParallelFamily J) :
      (F ≫ apex N 2).app (op ⦋0⦌) (node a _) = PairRect.corner c.tip := by
    have w : F.app (op ⦋0⦌) (node a _) = turn (c.cells.app (op ⦋0⦌) (node a _)) := by
      cases a
      · exact l
      exact r
    exact (tip_two _).trans ((congrArg ((N).δ 0) w).trans
      ((bridge_faces _).1.trans (congrArg PairRect.corner (node_tip c a))))
  exact detect h (fun i => (vertices (F ≫ apex N 2) i).1.trans (h one))

theorem last {d : K.{u+1} J ⟶ LinearPost.nerve k} {c : ConeData d 1}
    (p : Steps (input c)) : (N).δ 0 c.tip = vertex p.D := by
  have e : (N).δ 1 (input c).left = edge (p.a ≫ p.h) :=
    (long_eq _).symm.trans ((congrArg ((N).δ 1) p.left).trans (triangle_faces _ _).2.2)
  have v : (N).δ 0 (input c).left = c.tip := node_tip c zero
  erw [← v,← (N).δ_comp_δ_apply (i:=0) (j:=0) (by decide) (input c).left]
  exact (congrArg ((N).δ 0) e).trans (simplicialNerveVertices.injective rfl)

theorem projected_column (x : N _⦋1⦌) :
    (N).δ 2 (PairRect.corner x) = edge (proj (arrow x)) ∧ IsIso (gen (proj (arrow x))) :=
  ⟨(withPath_faces _ _ _ (walk_end _) _ (walk_start _)).1,proj_iso _⟩

theorem second_column {T : Input J (LinearPost.nerve k)} (p : Steps T)
    (H : K J ⊗ Δ[1] ⟶ mixed N 1)
    (w : yonedaEquiv (column Δ[1] one ≫ H) = (show (mixed N 1) _⦋1⦌ from p.wall)) :
    yonedaEquiv (column Δ[1] one ≫ H ≫ diagram N 1) = edge (proj (arrow (edge p.g))) ∧
    IsIso (gen (proj (arrow (edge p.g)))) := by
  refine ⟨?_,(projected_column _).2⟩
  rw [← assoc,SSet.yonedaEquiv_comp,w]
  change (N).map (front 1 1).op p.wall = _
  rw [show front 1 1 = SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)
    from by ext i : 3;fin_cases i <;> rfl,op_comp,FunctorToTypes.map_comp_apply]
  exact (congrArg ((N).δ 2) p.w3).trans (projected_column _).1

end GLCFoundations.BranchRect
