import GLCApexLiftComposition

/-! # The joined simplex as an enriched functor -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
variable (d : StringOf X p) (a : (ambient k) _⦋n⦌)
  (h : a.obj (pt (first n)) = model X)
  {i i' : V.{u} p} {j j' : V.{u} n}
theorem gridId (x : V.{u} (n+p+1)) :
    eId SSet (pt x) ≫ grid X d a h x x = eId SSet (lab X d a x) := by
  apply NatTrans.ext
  funext t b
  change (grid X d a h x x).app t _ = unit _ t
  obtain ⟨i,rfl⟩|⟨j,rfl⟩ := split x
  · rw [gridL,baseValue,Subsingleton.elim (arrow X d _) (𝟙 _),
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
def realize (h : a.obj (pt (first n)) = model X) : (ambient k).obj (op (block p n)) where
  obj := lab X d a
  map := grid X d a h
  map_id := gridId X d a h
  map_comp x y w := by
    apply NatTrans.ext
    funext t b
    refine comp_of_strict (J := V.{u} (n+p+1)) _ (grid X d a h) (gridId X d a h)
      x y w t b.1 b.2 ?_
    change ∀ (_ : (show V.{u} (n+p+1) from x) < y) (_ : (show V.{u} (n+p+1) from y) < w),
      (grid X d a h x w).app t (Right.join b.1 b.2) =
        (sHomComp _ _ _).app t ((grid X d a h x y).app t b.1, (grid X d a h y w).app t b.2)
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


end GLCFoundations.FieldStages.Weights.Transport
