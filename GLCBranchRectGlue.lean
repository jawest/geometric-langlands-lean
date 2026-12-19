import GLCBranchRectOverlap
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

variable {P : SSet.{u}}
  (v : WalkingParallelFamily J → (P ⟶ S)) (f : J → (Δ[1] ⊗ P ⟶ S))

def value (x : (K J).obj t) (y : P.obj t) : S.obj t :=
  match tag x with
  | .inl i => (f i).app t (word x,y)
  | .inr a => (v a).app t y

theorem value_node (a : WalkingParallelFamily J) (y : P.obj t) :
    value v f (node a t) y = (v a).app t y := rfl

def Compatible : Prop := ∀ i j t (y : P.obj t),
  (f i).app t (stdSimplex.const 1 j t,y) = (v (endpt j)).app t y

theorem value_leg (e : Compatible v f) (i : J) (x : (Δ[1] : SSet.{u}).obj t) (y : P.obj t) :
    value v f ((leg i).app t x) y = (f i).app t (x,y) := by
  rcases overlap i x with h|⟨j,rfl⟩
  · unfold value
    rw [h,read_word]
  rw [constant_leg,value_node,e]

/-- Descent with arbitrary simplicial parameters, keeping both vertices
even for an empty index. -/
def paste (e : Compatible v f) : K J ⊗ P ⟶ S where
  app _ z := value v f z.1 z.2
  naturality := by
    intro s t l
    funext z
    obtain ⟨x,y⟩ := z
    change value v f ((K J).map l x) (P.map l y) = S.map l (value v f x y)
    rcases casesOn x with ⟨i,w,rfl⟩|⟨a,rfl⟩
    · rw [show (K J).map l ((leg i).app s w) = (leg i).app t ((Δ[1] : SSet.{u}).map l w)
        from (congrFun ((leg i).naturality l) w).symm, value_leg v f e, value_leg v f e]
      exact congrFun ((f i).naturality l) (w,y)
    exact congrFun ((v a).naturality l) y

theorem paste_on (e : Compatible v f) (i : J) : (leg i ▷ P) ≫ paste v f e = f i := by
  apply NatTrans.ext
  funext t z
  exact value_leg v f e i z.1 z.2

def column (P : SSet.{u}) (a : WalkingParallelFamily J) : P ⟶ K J ⊗ P where
  app t x := (node a t,x)
  naturality _ _ _ := rfl

theorem paste_at (e : Compatible v f) (a : WalkingParallelFamily J) :
    column P a ≫ paste v f e = v a := rfl

end GLCFoundations.BranchRect
