import GLCSweepRecipe
/-! # Realization with prescribed mixed maps, using the strict block formulas -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (z : Recipe T X n)
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}

def grid : ∀ x y : V.{u} (n+p+1), paths x y ⟶ sHom (label T X d n x) (label T X d n y) :=
  let P := fun x y : V.{u} (n+p+1) => paths x y ⟶ sHom (label T X d n x) (label T X d n y)
  casesLR (fun x => ∀ y, P x y)
    (fun i => casesLR (P (L n i))
      (fun i' => baseMap X d n i i' ≫ relabel (labelL T X d i).symm (labelL T X d i').symm)
      (fun j => z.map d i j ≫ relabel (labelL T X d i).symm (labelR T X d j).symm))
    (fun j => casesLR (P (R p j))
      (fun i => noMap i j _)
      (fun j' => ChosenFiniteProducts.toUnit _ ≫ eId SSet T ≫
        relabel (labelR T X d j).symm (labelR T X d j').symm))

theorem gridL (a : (paths (L n i) (L n i')).obj t) :
    (Sweep.grid T X z d (L n i) (L n i')).app t a =
      Right.move (labelL T X d i).symm (labelL T X d i').symm (baseValue X d a) := by
  rw [Sweep.grid]; dsimp only; rw [casesL,casesL]; rfl

theorem gridR (a : (paths (R p j) (R p j')).obj t) :
    (Sweep.grid T X z d (R p j) (R p j')).app t a =
      Right.move (labelR T X d j).symm (labelR T X d j').symm (unit T t) := by
  rw [Sweep.grid]; dsimp only; rw [casesR,casesR]; rfl

theorem gridCross (a : (cross i j).obj t) :
    (Sweep.grid T X z d (L n i) (R p j)).app t a =
      Right.move (labelL T X d i).symm (labelR T X d j).symm (eval T X d z a) := by
  rw [Sweep.grid]; dsimp only; rw [casesL,casesR]; rfl

theorem gridId (x : V.{u} (n+p+1)) :
    eId SSet (pt x) ≫ Sweep.grid T X z d x x = eId SSet (label T X d n x) := by
  apply NatTrans.ext
  funext t a
  change (Sweep.grid T X z d x x).app t _ = unit _ t
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [Sweep.gridL,baseValue,Subsingleton.elim (arrow X d _) (𝟙 _),
      CategoryTheory.Functor.map_id,eHomEquiv_id]
    exact move_unit _
  rw [gridR,move_unit]

theorem base_cross (b : (paths (L n i') (L n i)).obj t) (a : (cross i j).obj t) :
    eval T X d z (Right.join b a) = (sHomComp (stage X d i') (stage X d i) T).app t
      (baseValue X d b,eval T X d z a) := by
  unfold eval
  rw [z.before]
  change (underlyingMap ((Outgoing.maps T).map ((stages X).map (arrow X d b)).op)).app t _ = _
  rw [Outgoing.maps_restrict,← ConeTrack.precomposition]
  rfl

set_option maxHeartbeats 600000 in
def realize : (ambient k).obj (op (block p n)) where
  obj := label T X d n
  map := Sweep.grid T X z d
  map_id := Sweep.gridId T X z d
  map_comp x y w := by
    apply NatTrans.ext
    funext t a
    refine comp_of_strict (J := V.{u} (n+p+1)) _ (Sweep.grid T X z d) (Sweep.gridId T X z d)
      x y w t a.1 a.2 ?_
    change ∀ (_ : (show V.{u} (n+p+1) from x) < y) (_ : (show V.{u} (n+p+1) from y) < w),
      (Sweep.grid T X z d x w).app t (Right.join a.1 a.2) =
        (sHomComp _ _ _).app t ((Sweep.grid T X z d x y).app t a.1, (Sweep.grid T X z d y w).app t a.2)
    intro h g
    obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
    · obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
      · rw [Sweep.gridL,Sweep.gridL,Sweep.gridL,← move_comp,base_base]
      rw [gridCross,Sweep.gridL,gridCross,← move_comp,base_cross]
    · obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
      · exact (not_lt_of_ge (sep w y).le g).elim
      rw [gridCross,gridCross,gridR,← move_comp]
      unfold eval
      rw [z.after]
      exact congrArg (move _ _) (congrFun (NatTrans.congr_app (e_comp_id SSet (stage X d x) T) t)
        (eval T X d z a.1)).symm
    · exact (not_lt_of_ge (sep y x).le h).elim
    obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
    · exact (not_lt_of_ge (sep w y).le g).elim
    rw [gridR,gridR,gridR,← move_comp]
    exact congrArg (move _ _) (congrFun (NatTrans.congr_app (e_comp_id SSet T T) t)
      (unit T t)).symm

theorem realize_front :
    (ambient k).map (front p n).op (Sweep.realize T X z d) = strict (d ⋙ stages X) := by
  apply nerve_ext (fun i => labelL T X d i)
  intro i j t a
  let b := ((SimplicialThickening.functor (act (front p n))).map (pt i) (pt j)).app t a
  change Right.move (labelL T X d i) (labelL T X d j)
    ((Sweep.grid T X z d (L n i) (L n j)).app t b) = baseValue X d b
  rw [Sweep.gridL]
  exact move_move (labelL T X d i).symm (labelL T X d j).symm _

theorem realize_back :
    (ambient k).map (back p n).op (Sweep.realize T X z d) = peak T n := by
  apply nerve_ext (fun i => labelR T X d i)
  intro i j t a
  let b := ((SimplicialThickening.functor (act (back p n))).map (pt i) (pt j)).app t a
  change Right.move (labelR T X d i) (labelR T X d j)
    ((Sweep.grid T X z d (R p i) (R p j)).app t b) = unit T t
  rw [gridR]
  exact move_move (labelR T X d i).symm (labelR T X d j).symm _

end GLCFoundations.FieldStages.Weights.Sweep
