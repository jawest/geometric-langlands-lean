import GLCPairRectBoundary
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

theorem slice (b : Bool) (i : Fin 2) :
    (atTime K i ≫ compare c).app _ (generator b) =
      yonedaEquiv (atTime _ i ≫ panel (cell c b)) := by
  let x : (Δ[1] : SSet.{u+1}) _⦋1⦌ := ULift.up (𝟙 ⦋1⦌)
  have e : (leg b).app _ x = generator b := (SSet.yonedaEquiv (X := K.{u+1}) (n := ⦋1⦌)).apply_symm_apply (generator b)
  change (compare c).app _ (generator b,stdSimplex.const 1 i _) = _
  exact (congrArg (fun w => (compare c).app _ (w,stdSimplex.const 1 i _)) e.symm).trans
    (compare_app c b x _)

theorem finish : atTime _ 1 ≫ compare c = c.cells :=
  detect fun b => (slice c b 1).trans (borders (cell c b)).2.1

theorem constant_tip (z : N _⦋3⦌) (x : (Δ[2] : SSet.{u+1}).obj t) :
    (apex N 0).app t (((yonedaEquiv (X := mixed N 0) (n := ⦋2⦌)).symm z).app t x) =
      (apex N 0).app (op ⦋1⦌) ((mixed N 0).δ (1 : Fin 3) z) := by
  refine Eq.trans (congrFun ((apex N 0).naturality x.down.op) z) ?_
  exact (congrFun ((apex N 0).naturality (SimplexCategory.δ (1 : Fin 3)).op) z).symm

theorem tip_fixed : compare c ≫ apex N 0 = Cocones.fixed _ c.tip := by
  apply NatTrans.ext
  funext t z
  obtain ⟨x,y⟩ := z
  obtain ⟨b,w,rfl⟩ : ∃ b w, (leg b).app t w = x := ⟨_,_,cover x⟩
  change (apex N 0).app t ((compare c).app t ((leg b).app t w,y)) = c.tip
  rw [compare_app]
  let T := cell c b
  let a := bridge (short12 T) (first T)
  refine (constant_tip a (wedge.app t (w,y))).trans ?_
  refine (congrArg ((apex N 0).app (op ⦋1⦌))
    ((face2 1 a).trans (bridge_faces T).2.1)).trans ?_
  exact congrFun (NatTrans.congr_app c.tail _) (generator b)

abbrev cells := atTime K 0 ≫ compare c
abbrev newDiagram := cells c ≫ diagram N 0

def newCocone : ConeData (newDiagram c) 0 where
  cells := cells c
  tip := c.tip
  base := rfl
  tail := by unfold cells; rw [assoc,tip_fixed]; rfl

theorem new_cell (b : Bool) : cell (newCocone c) b = replacement (cell c b) :=
  (slice c b 0).trans (borders (cell c b)).1

end GLCFoundations.PairRect
