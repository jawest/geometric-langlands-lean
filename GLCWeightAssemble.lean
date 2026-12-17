import GLCWeightRealize
import GLCWeightReindex
/-! # Assembly in the join-generated fixed target fiber -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q : ℕ}
variable (z : (BK.total T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}


set_option maxHeartbeats 600000 in
theorem realize_map (f : ⦋q⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    realize T X ((BK.total T X).map g.op z) (res X d f) =
      (ambient k).map (both f g).op (realize T X z d) := by
  apply nerve_ext (label_map T X d f g)
  intro x y t a
  obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
  · refine moved_grid T X z d f g (moveL f g x) (moveL f g y) a
      (labelL T X _ x) (labelL T X _ y) (labelL T X d _) (labelL T X d _) ?_
    rw [gridL,gridL,cancel_move,cancel_move]
    rfl
  · refine moved_grid T X z d f g (moveL f g x) (moveR f g y) a
      (labelL T X _ x) (labelR T X _ y) (labelL T X d _) (labelR T X d _) ?_
    rw [gridCross,gridCross,cancel_move,cancel_move]
    exact read_reindex T X z d f g a
  · exact (not_le_of_gt (sep y x) (SimplicialThickening.Path.le (a.obj 0))).elim
  refine moved_grid T X z d f g (moveR f g x) (moveR f g y) a
    (labelR T X _ x) (labelR T X _ y) (labelR T X d _) (labelR T X d _) ?_
  rw [gridR,gridR,cancel_move,cancel_move]

def fromEnd : (fiber T X) _⦋n⦌ :=
  ⟨{tip := peak T n
    cells := {
      app t a := realize T X z a.down
      naturality := by
        intro s t θ
        funext a
        have e := realize_map T X z (p := s.unop.len) a.down (arr θ.unop) (𝟙 ⦋n⦌)
        rw [op_id,FunctorToTypes.map_id_apply] at e
        exact e }
    base := by
      apply NatTrans.ext
      funext t a
      exact realize_front T X z (p := t.unop.len) a.down
    tail := by
      apply NatTrans.ext
      funext t a
      exact realize_back T X z (p := t.unop.len) a.down },rfl⟩

def sectionMap : SSet.uliftFunctor.{u+1}.obj (BK.total T X) ⟶ fiber T X where
  app t b := fromEnd T X (n := t.unop.len) b.down
  naturality := by
    intro s t θ
    funext b
    apply Subtype.ext
    apply ConeData.ext
    · change peak T t.unop.len = (ambient k).map θ (peak T s.unop.len)
      rw [peak,peak,← FunctorToTypes.map_comp_apply]; rfl
    apply NatTrans.ext
    funext r a
    have e := realize_map T X (n := s.unop.len) b.down (p := r.unop.len) a.down
      (𝟙 ⦋r.unop.len⦌) (arr θ.unop)
    unfold res at e
    rw [op_id,FunctorToTypes.map_id_apply] at e
    exact e

end GLCFoundations.FieldStages.Weights
