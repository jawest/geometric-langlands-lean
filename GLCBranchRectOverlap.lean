import GLCBranchRectShape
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

def endpt (i : Fin 2) : WalkingParallelFamily J := if i = 0 then zero else one

theorem constant_leg (b : J) (i : Fin 2) :
    (leg.{u} b).app t (stdSimplex.const 1 i t) = node (endpt i) t := by
  apply ULift.ext
  fin_cases i <;> apply ComposableArrows.ext (fun _ => rfl) <;> intro j hj <;> rfl

theorem tag_node (a : WalkingParallelFamily J) : tag (node.{u} a t) = .inr a := rfl

theorem read_word (b : J) (x : (Δ[1] : SSet.{u}).obj t) :
    word ((leg b).app t x) = x := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change index.obj ((ComposableArrows.mk₁ (branch b)).obj (x.down.toOrderHom i)) =
    x.down.toOrderHom i
  generalize x.down.toOrderHom i = j
  fin_cases j <;> rfl

theorem tag_cross (b : J) (i j : Fin 2) (f : i ⟶ j) (h : i ≠ j) :
    label ((ComposableArrows.mk₁ (branch b)).map f) = .inl b := by
  have l := leOfHom f
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | rfl | exact (by contradiction)

theorem overlap (b : J) (x : (Δ[1] : SSet.{u}).obj t) :
    tag ((leg b).app t x) = .inl b ∨ ∃ i, x = stdSimplex.const 1 i t := by
  let a := x.down.toOrderHom
  by_cases e : a 0 = a (Fin.last _)
  · right
    refine ⟨a 0,?_⟩
    apply stdSimplex.objEquiv.injective
    ext i : 3
    exact le_antisymm ((a.monotone (Fin.le_last i)).trans e.ge) (a.monotone (Fin.zero_le i))
  exact Or.inl (tag_cross b _ _ (homOfLE (a.monotone (Fin.zero_le _))) e)

theorem casesOn (x : (K.{u} J).obj t) :
    (∃ i y, x = (leg i).app t y) ∨ ∃ a, x = node a t := by
  have q := cover x
  cases e : tag x with
  | inl i => rw [e] at q; exact Or.inl ⟨i,word x,Eq.symm q⟩
  | inr a => rw [e] at q; exact Or.inr ⟨a,Eq.symm q⟩

theorem detect {f g : K J ⟶ S}
    (v : ∀ a, f.app (op ⦋0⦌) (node a _) = g.app _ (node a _))
    (e : ∀ b, f.app _ (generator b) = g.app _ (generator b)) : f = g := by
  apply NatTrans.ext
  funext t x
  rcases casesOn x with ⟨i,y,rfl⟩ | ⟨a,rfl⟩
  · have r : leg i ≫ f = leg i ≫ g := by
      apply yonedaEquiv.injective
      unfold leg
      rw [SSet.yonedaEquiv_comp,SSet.yonedaEquiv_comp,Equiv.apply_symm_apply,e]
    exact congrFun (NatTrans.congr_app r t) y
  let l := (SimplexCategory.const t.unop ⦋0⦌ 0).op
  exact (congrFun (f.naturality l) (node a _)).trans
    ((congrArg (S.map l) (v a)).trans (congrFun (g.naturality l) (node a _)).symm)

end GLCFoundations.BranchRect
