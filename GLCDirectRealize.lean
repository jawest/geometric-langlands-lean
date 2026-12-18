import GLCDirectCompose
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {C : Type (u+1)} [Category.{u} C] [SimplicialCategory C]
variable {J : Type u} {X Y Z : C}
variable {a : (SimplicialNerve C) _⦋n⦌} {b : (SimplicialNerve C) _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}
open Transport (crush crushR short)
variable (D : Finset J ⥤ C) (d : Word J p) (a : (SimplicialNerve C) _⦋n⦌) (W : Grid D a)
theorem gridId (x : V.{u} (n+p+1)) :
    eId SSet (pt x) ≫ grid D d a W x x = eId SSet (lab D d a x) := by
  apply NatTrans.ext
  funext t b
  change (grid D d a W x x).app t _ = unit _ t
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [gridL,baseValue,Subsingleton.elim (baseArrow d _) (𝟙 _),
      CategoryTheory.Functor.map_id,eHomEquiv_id]
    exact move_unit _
  rw [gridR]
  have u : short (unit (pt (R p j)) t) = unit (pt j) t := by
    apply flags_ext
    intro r
    rw [short,push_set]
    exact Set.image_singleton.trans (congrArg (fun z => ({z} : Set (V n))) (crushR j))
  erw [tailVal,u,show (a.map (pt j) (pt j)).app t (unit _ t) = unit _ t from
    congrFun (NatTrans.congr_app (a.map_id _) t) PUnit.unit,move_unit]

set_option maxHeartbeats 600000 in
def realize (W : Grid D a) : (SimplicialNerve C).obj (op (block p n)) where
  obj := lab D d a
  map := grid D d a W
  map_id := gridId D d a W
  map_comp x y w := by
    apply NatTrans.ext
    funext t b
    refine comp_of_strict (J := V.{u} (n+p+1)) _ (grid D d a W) (gridId D d a W)
      x y w t b.1 b.2 ?_
    change ∀ (_ : (show V.{u} (n+p+1) from x) < y) (_ : (show V.{u} (n+p+1) from y) < w),
      (grid D d a W x w).app t (Right.join b.1 b.2) =
        (sHomComp _ _ _).app t ((grid D d a W x y).app t b.1, (grid D d a W y w).app t b.2)
    intro lt g
    obtain ⟨x,rfl⟩|⟨x,rfl⟩ := split x <;> obtain ⟨y,rfl⟩|⟨y,rfl⟩ := split y
    · obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
      · rw [gridL,gridL,gridL,← move_comp,base_base]
      rw [gridCross,gridL,gridCross,← move_comp,attach_prefix]
    · obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
      · exact (not_lt_of_ge (sep w y).le g).elim
      rw [gridCross,gridCross,gridR,← move_comp]
      rw [suffix]
    · exact (not_lt_of_ge (sep y x).le lt).elim
    obtain ⟨w,rfl⟩|⟨w,rfl⟩ := split w
    · exact (not_lt_of_ge (sep w y).le g).elim
    rw [gridR,gridR,gridR,← move_comp]
    rw [tail_join]

theorem front_eq :
    (SimplicialNerve C).map (front p n).op (realize D d a W) = strict (d ⋙ D) := by
  apply nerve_ext (fun i => labL D d a i)
  intro i j t b
  let v := ((SimplicialThickening.functor (act (front p n))).map (pt i) (pt j)).app t b
  change Right.move (labL D d a i) (labL D d a j)
    ((grid D d a W (L n i) (L n j)).app t v) = baseValue D d v
  rw [gridL]
  exact move_move (labL D d a i).symm (labL D d a j).symm _

theorem back_eq :
    (SimplicialNerve C).map (back p n).op (realize D d a W) = a := by
  apply nerve_ext (fun i => labR D d a i)
  intro i j t b
  let v := ((SimplicialThickening.functor (act (back p n))).map (pt i) (pt j)).app t b
  have e : short v = b := by
    apply flags_ext
    intro r
    rw [short,push_set]
    change act (Transport.crush p n) '' (act (back p n) '' _) = _
    rw [Set.image_image]
    exact (Set.image_congr (fun x _ => crushR (p := p) x)).trans (Set.image_id _)
  change Right.move (labR D d a i) (labR D d a j)
    ((grid D d a W (R p i) (R p j)).app t v) = _
  rw [gridR,move_move (labR D d a i).symm (labR D d a j).symm]
  erw [tailVal,e]
end GLCFoundations.FieldStages.Weights.Direct
