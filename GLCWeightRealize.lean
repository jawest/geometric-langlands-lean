import GLCWeightGrid

/-! # The actual enriched functor on a joined simplex -/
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


theorem gridId (x : V.{u} (n+p+1)) :
    eId SSet (pt x) ≫ grid T X z d x x = eId SSet (label T X d n x) := by
  apply NatTrans.ext
  funext t a
  change (grid T X z d x x).app t _ = unit _ t
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [gridL,baseValue,Subsingleton.elim (arrow X d _) (𝟙 _),
      CategoryTheory.Functor.map_id,eHomEquiv_id]
    exact move_unit _
  rw [gridR,move_unit]

theorem base_cross (b : (paths (L n i') (L n i)).obj t) (a : (cross i j).obj t) :
    readEnd T X z d (Right.join b a) = (sHomComp (stage X d i') (stage X d i) T).app t
      (baseValue X d b,readEnd T X z d a) := by
  rw [readEnd_base T X z d b a (arrow X d b)]
  change (underlyingMap ((Outgoing.maps T).map ((stages X).map (arrow X d b)).op)).app t _ = _
  rw [Outgoing.maps_restrict,← ConeTrack.precomposition]
  rfl

theorem base_base {i'' : V.{u} p} (a : (paths (L n i) (L n i')).obj t)
    (b : (paths (L n i') (L n i'')).obj t) :
    baseValue X d (Right.join a b) = (sHomComp (stage X d i) (stage X d i') (stage X d i'')).app t
      (baseValue X d a,baseValue X d b) := by
  unfold baseValue
  rw [Subsingleton.elim (arrow X d (Right.join a b)) (arrow X d a ≫ arrow X d b),
    CategoryTheory.Functor.map_comp,strictComp]

set_option maxHeartbeats 600000 in
def realize : (ambient k).obj (op (block p n)) where
  obj := label T X d n
  map := grid T X z d
  map_id := gridId T X z d
  map_comp x y w := by
    apply NatTrans.ext
    funext t a
    refine comp_of_strict (J := V.{u} (n+p+1)) _ (grid T X z d) (gridId T X z d)
      x y w t a.1 a.2 ?_
    change ∀ (_ : (show V.{u} (n+p+1) from x) < y) (_ : (show V.{u} (n+p+1) from y) < w),
      (grid T X z d x w).app t (Right.join a.1 a.2) =
        (sHomComp _ _ _).app t ((grid T X z d x y).app t a.1, (grid T X z d y w).app t a.2)
    intro h g
    obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
    · obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
      · rw [gridL,gridL,gridL,← move_comp,base_base]
      rw [gridCross,gridL,gridCross,← move_comp,base_cross]
    · obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
      · exact (not_lt_of_ge (sep w y).le g).elim
      rw [gridCross,gridCross,gridR,← move_comp,readEnd_tail]
      exact congrArg (move _ _) (congrFun (NatTrans.congr_app (e_comp_id SSet (stage X d x) T) t)
        (readEnd T X z d a.1)).symm
    · exact (not_lt_of_ge (sep y x).le h).elim
    obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
    · exact (not_lt_of_ge (sep w y).le g).elim
    rw [gridR,gridR,gridR,← move_comp]
    exact congrArg (move _ _) (congrFun (NatTrans.congr_app (e_comp_id SSet T T) t)
      (unit T t)).symm

theorem realize_front :
    (ambient k).map (front p n).op (realize T X z d) = strict (d ⋙ stages X) := by
  apply nerve_ext (fun i => labelL T X d i)
  intro i j t a
  let b := ((SimplicialThickening.functor (act (front p n))).map (pt i) (pt j)).app t a
  change move (labelL T X d i) (labelL T X d j)
    ((grid T X z d (L n i) (L n j)).app t b) = baseValue X d b
  rw [gridL]
  exact move_move (labelL T X d i).symm (labelL T X d j).symm _

theorem realize_back :
    (ambient k).map (back p n).op (realize T X z d) = peak T n := by
  apply nerve_ext (fun i => labelR T X d i)
  intro i j t a
  let b := ((SimplicialThickening.functor (act (back p n))).map (pt i) (pt j)).app t a
  change move (labelR T X d i) (labelR T X d j)
    ((grid T X z d (R p i) (R p j)).app t b) = unit T t
  rw [gridR]
  exact move_move (labelR T X d i).symm (labelR T X d j).symm _

end GLCFoundations.FieldStages.Weights
