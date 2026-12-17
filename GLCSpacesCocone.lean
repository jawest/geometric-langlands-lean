import GLCSpacesFunctor
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces
open CoherentNerve.Span (turn reverse turn_turn turn_comp clock)
open CoherentNerve.Right (arr)
open Cylinder (revTime revTime_map revTime_clock)
open EndpointPath (I)
open scoped Classical
variable {X Y Z : SSet.{u}} {t s : SimplexCategoryᵒᵖ} {n : ℕ}

open CoherentNerve.Cocones

variable {K S T : SSet.{u}}

/-- Apply a map of simplicial sets to every mixed simplex of a join. -/
def applyMixed (p : S ⟶ T) (n : ℕ) : mixed S n ⟶ mixed T n where
  app t := p.app (op (block t.unop.len n))
  naturality _ _ φ := p.naturality (both (arr φ.unop) (𝟙 ⦋n⦌)).op

def applyCone (p : S ⟶ T) {d : K ⟶ S} (x : ConeData d n) : ConeData (d ≫ p) n where
  tip := p.app _ x.tip
  cells := x.cells ≫ applyMixed p n
  base := by
    apply NatTrans.ext
    funext t a
    exact (congrFun (p.naturality (front t.unop.len n).op) (x.cells.app t a)).symm.trans
      (congrArg (p.app t) (congrFun (NatTrans.congr_app x.base t) a))
  tail := by
    apply NatTrans.ext
    funext t a
    exact (congrFun (p.naturality (back t.unop.len n).op) (x.cells.app t a)).symm.trans
      (congrArg (p.app _) (congrFun (NatTrans.congr_app x.tail t) a))

def push (p : S ⟶ T) (d : K ⟶ S) : under d ⟶ under (d ≫ p) where
  app _ x := applyCone p x
  naturality := by
    intro i j φ
    funext x
    apply ConeData.ext
    · exact congrFun (p.naturality φ) x.tip
    apply NatTrans.ext
    funext t a
    exact congrFun (p.naturality (both (𝟙 ⦋t.unop.len⦌) (arr φ.unop)).op) (x.cells.app t a)

theorem push_target (p : S ⟶ T) (d : K ⟶ S) :
    push p d ≫ target (d ≫ p) = target d ≫ p := rfl

open CoherentNerve (trianglePath)
variable {C D : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
  [Category.{u} D] [SimplicialCategory D]

theorem path_image (G : EnrichedFunctor SSet.{u} C D) (x : (SimplicialNerve C) _⦋2⦌) :
    trianglePath ((onNerve G).app _ x) =
      (G.map _ _).app (op ⦋1⦌) (trianglePath x) := rfl

theorem move_image (G : EnrichedFunctor SSet.{u} C D) {A B A' B' : C}
    (l : A = A') (r : B = B') (x : (sHom A B).obj t) :
    CoherentNerve.Right.move (congrArg G.obj l) (congrArg G.obj r) ((G.map A B).app t x) =
      (G.map A' B').app t (CoherentNerve.Right.move l r x) := by
  subst A' B'
  rfl

end GLCFoundations.Spaces
