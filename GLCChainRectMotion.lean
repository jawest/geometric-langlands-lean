import GLCChainRectStationary
import GLCChainRectStep
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite
open MonoidalCategory SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.ChainRect
open scoped Classical LinearPost
open CoherentNerve LinearPost PathRect
open FieldStages.Weights.Telescope.Ordinal
open FieldStages.Weights.Telescope (naturals)
variable {k : Type u} [Field k] {t s r : SimplexCategoryᵒᵖ} {n : ℕ}
variable {X Y Z W : Obj k}
variable {S : SSet.{u}} {A B U : Finset ℕ} {p j q w : ℕ}

variable {m : ℕ}
def index (h : m < n) : Fin (n+2) := ⟨m+1,by omega⟩

theorem column_edge (h : m < n) :
    sweep m ((column (index h)).app _ (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋1⦌))) =
      naturals.δ 0 (naturals.δ 3 (next_slot h).block.y) := by
  apply ULift.ext
  refine ComposableArrows.ext (fun i => ?_) (fun _ _ => Subsingleton.elim _ _)
  fin_cases i
  · change slide m (m+1) 0 = 2*m+1
    unfold slide label;split_ifs <;> omega
  change slide m (m+1) 1 = 2*(m+1)
  unfold slide label;split_ifs <;> omega

theorem moving (h : m < n) {F L : Family (LinearPost.nerve k)}
    (f : FaceOn F (row n m).support)
    (a : L.dom (panel n m)) (b : ((next_slot h).patch f).Extends L) :
    column (index h) ≫ prism L a =
      SSet.yonedaEquiv.symm (edge (proj (short12 ((next_slot h).input f)))) := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  let d := next_slot h
  let G := d.patch f
  have gy : G.dom d.block.support := Finset.Subset.refl _
  have ly : L.dom d.block.support := b.1 gy
  have y : L.val d.block.y ly = DoubleRect.turn (d.input f) :=
    (b.2 _ gy ly).trans (d.block.recover _)
  have t := L.nat (SimplexCategory.δ (3 : Fin 4)).op d.block.y ly
  have v := L.nat (SimplexCategory.δ (0 : Fin 3)).op (naturals.δ 3 d.block.y)
    (L.down ly (monotone_nodes _ _))
  refine (L.val_eq _ _ (column_edge.{u+1} h)).trans (v.trans ?_)
  exact (congrArg ((LinearPost.nerve k).δ 0) (t.trans
    (congrArg ((LinearPost.nerve k).δ 3) y))).trans (DoubleRect.turn_proj _)

end GLCFoundations.ChainRect
