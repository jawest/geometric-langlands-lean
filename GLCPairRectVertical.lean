import GLCPairRectResult
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PairRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open CoherentNerve.Cocones
open SSet (stdSimplex yonedaEquiv)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}}

local notation "N" => LinearPost.nerve k
variable {d : K.{u+1} ⟶ LinearPost.nerve k} (c : ConeData d 0)

/-- Vertical segments at the actual objects in the nerve, common to
both branches. -/
def column (i : Fin 2) : Δ[1] ⟶ K.{u} ⊗ Δ[1] where
  app _ x := (ULift.up ((CategoryTheory.Functor.const _).obj
    (if i = 0 then WalkingParallelPair.zero else WalkingParallelPair.one)),x)
  naturality _ _ _ := rfl

theorem column_eq (b : Bool) (i : Fin 2) : column i ≫ compare c = side i ≫ panel (cell c b) := by
  apply NatTrans.ext
  funext t y
  have e : (column i).app t y = ((leg b).app t (stdSimplex.const 1 i t),y) := by
    refine Prod.ext ?_ rfl
    apply ULift.ext
    fin_cases i <;> apply ComposableArrows.ext (fun _ => rfl) <;>
      intro j hj <;> rfl
  exact (congrArg ((compare c).app t) e).trans (compare_app c b _ y)

theorem columns (b : Bool) :
    yonedaEquiv (column 0 ≫ compare c) = (mixed N 0).σ (0 : Fin 1) ((N).δ 1 (cell c b)) ∧
    yonedaEquiv (column 1 ≫ compare c) = corner ((N).δ 0 (cell c b)) ∧
    yonedaEquiv (column 1 ≫ compare c ≫ diagram N 0) = edge (proj (short12 (cell c b))) := by
  rw [← assoc,column_eq c b,column_eq c b]
  obtain ⟨_,_,a,v⟩ := borders (cell c b)
  rw [a]
  refine ⟨v,rfl,?_⟩
  rw [SSet.yonedaEquiv_comp,a]
  let T := cell c b
  let g := short12 T
  change (N).map (front 1 0).op (withPath (proj g) g (walk g) (walk_end g)) = _
  rw [show front 1 0 = SimplexCategory.δ (2 : Fin 3) from by ext j : 3; fin_cases j <;> rfl]
  exact (withPath_faces _ _ _ (walk_end g) _ (walk_start g)).1

open scoped FieldStages.Weights
open FieldStages.Weights (Ch ambient)

theorem lifted (A : Ch k) {D : K ⟶ ambient k} (x : ConeData D 0) :
    let y := (LinearPost.lift A D).app (op ⦋0⦌) x
    let H := compare y ≫ Spaces.applyMixed (toKan k) 0
    (newCocone y).tip = (toModules A).app _ x.tip ∧
    atTime _ 0 ≫ H = (newCocone y).cells ≫ Spaces.applyMixed (toKan k) 0 ∧
    atTime _ 1 ≫ H = x.cells ≫ Spaces.applyMixed (Spaces.toSpaces A) 0 := by
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · rw [← assoc]; rfl
  rw [← assoc,finish]
  apply NatTrans.ext
  funext t z
  exact congrFun (NatTrans.congr_app (forget_eq A) (op (block t.unop.len 0))) (x.cells.app t z)

end GLCFoundations.PairRect
