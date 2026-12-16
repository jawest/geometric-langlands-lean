import GLCSpanAssembly
/-! # The arm and interval determine the entire coherent simplex -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span
open Corner Right
variable {n m l : ℕ}

variable {i j : V.{u} n} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z T : C} {f : F ⟶ G} {g : F ⟶ Z}



private theorem align {B D E H X Y : C} (p : B = D) (q : E = H)
    (h : B = X) (k : E = Y) (h' : D = X) (k' : H = Y)
    (a : (sHom B E).obj t) (b : (sHom D H).obj t)
    (e : move h k a = move h' k' b) : move p q a = b := by
  subst D H X Y
  exact e

private theorem loop (w : (SimplicialNerve C) _⦋n⦌) {i : V.{u} n} (p : (paths i i).obj t) :
    (w.map (pt i) (pt i)).app t p = unit (w.obj _) t := by
  have e : p = unit (pt i) t := by
    apply flags_ext
    intro r
    ext y
    change y ∈ (p.obj r).I ↔ y = i
    exact ⟨fun h => le_antisymm ((p.obj r).le_right _ h) ((p.obj r).left_le _ h),
      fun h => h.symm ▸ (p.obj r).left⟩
  rw [e]
  exact congrFun (NatTrans.congr_app (w.map_id _) t) PUnit.unit

private theorem tails (w : Side f T n) (w' : Side g T n) (a : (paths (tag i) (tag j)).obj t)
    (p : w.val.obj (pt (tag i)) = w'.val.obj (pt (tag i)))
    (q : w.val.obj (pt (tag j)) = w'.val.obj (pt (tag j))) :
    move p q ((w.val.map _ _).app t a) = (w'.val.map _ _).app t a := by
  apply align p q (at_tag w i) (at_tag w j) (at_tag w' i) (at_tag w' j)
  rw [← block_unBlock a, on_block, on_block]

private theorem longs (w : Side f T n) (w' : Side g T n) (a : (paths (src n) (tag i)).obj t)
    (p : w.val.obj (pt (src n)) = w'.val.obj (pt (src n)))
    (q : w.val.obj (pt (tag i)) = w'.val.obj (pt (tag i)))
    (h : (track w i).app t (undo a,bit a) = (track w' i).app t (undo a,bit a)) :
    move p q ((w.val.map _ _).app t a) = (w'.val.map _ _).app t a := by
  apply align p q (at_src w) (at_tag w i) (at_src w') (at_tag w' i)
  rw [← recover_long a]
  exact h

theorem side_ext {w w' : Side f T n} (ha : ∀ i, arm w i = arm w' i)
    (hh : ∀ i, track w i = track w' i) : w = w' := by
  apply Wing.ext
  have h (x : V.{u} (n+2)) : w.val.obj (pt x) = w'.val.obj (pt x) := by
    obtain rfl|rfl|⟨i,rfl⟩ := cases3 x
    · exact (at_src w).trans (at_src w').symm
    · exact (at_mid w).trans (at_mid w').symm
    exact (at_tag w i).trans (at_tag w' i).symm
  apply nerve_ext h
  intro x y t a
  have hxy : x ≤ y := SimplicialThickening.Path.le (a.obj 0)
  obtain rfl|rfl|⟨i,rfl⟩ := cases3 x <;> obtain rfl|rfl|⟨j,rfl⟩ := cases3 y
  · rw [loop,loop,move_unit]
  · apply align _ _ (at_src w) (at_mid w) (at_src w') (at_mid w')
    rw [stem_unique a,on_base,on_base]
  · exact longs w w' a _ _ (congrFun (NatTrans.congr_app (hh j) t) _)
  · exact (not_le_of_gt (src_mid.{u} n) hxy).elim
  · rw [loop,loop,move_unit]
  · apply align _ _ (at_mid w) (at_tag w j) (at_mid w') (at_tag w' j)
    rw [← recover_short a]
    exact congrFun (NatTrans.congr_app (ha j) t) (undo a)
  · exact (not_le_of_gt ((src_mid n).trans (mid_tag i)) hxy).elim
  · exact (not_le_of_gt (mid_tag i) hxy).elim
  exact tails w w' a _ _

theorem tail_cases (x : V.{u} (n+1)) :
    x = first _ ∨ ∃ i : V.{u} n, x = bump (flip i) := by
  obtain h|⟨i,rfl⟩ := split x
  · exact .inl h
  exact .inr ⟨flip i,congrArg bump (flip_flip i).symm⟩

private theorem seam_bit (a : (paths (first (n+1)) (bump (flip i))).obj t) :
    bit (((SimplicialThickening.functor (act (seam n))).map _ _).app t a) = clock t 0 := by
  apply ULift.ext
  classical
  apply (show ∀ (x y : t.unop ⟶ ⦋1⦌), (∀ r, x.toOrderHom r = y.toOrderHom r) → x = y from
    by intro x y h; ext r : 3; exact h r)
  intro r
  change (if mid n ∈ act (seam n) '' (a.obj r).I then (1 : Fin 2) else 0) = 0
  rw [if_neg]
  rintro ⟨x,_,e⟩
  obtain rfl|⟨j,rfl⟩ := tail_cases x
  · exact (src_mid.{u} n).ne e
  exact (mid_tag j).ne e.symm

theorem seam_eq {w : Side f T n} {w' : Side g T n}
    (h : ∀ (i : V.{u} n) (t : SimplexCategoryᵒᵖ) (a : (leg i).obj t),
      (track w i).app t (a,clock t 0) = (track w' i).app t (a,clock t 0)) :
    (SimplicialNerve C).map (seam n).op w.val = (SimplicialNerve C).map (seam n).op w'.val := by
  have e (x : V.{u} (n+1)) :
      w.val.obj (pt (act (seam n) x)) = w'.val.obj (pt (act (seam n) x)) := by
    obtain rfl|⟨i,rfl⟩ := tail_cases x
    · exact (at_src w).trans (at_src w').symm
    exact (at_tag w i).trans (at_tag w' i).symm
  refine nerve_ext e ?_
  intro x y t a
  obtain rfl|⟨i,rfl⟩ := tail_cases x <;> obtain rfl|⟨j,rfl⟩ := tail_cases y
  · rw [loop,loop,move_unit]
  · let b : (paths (src n) (tag j)).obj t :=
      ((SimplicialThickening.functor (act (seam n))).map _ _).app t a
    refine longs w w' b _ _ ?_
    rw [show bit b = _ from seam_bit a]
    exact h j t _
  · exact (not_le_of_gt (Fin.succ_pos i.down.rev)
      (show i.down.rev.succ ≤ 0 from (show bump (flip i) ≤ first _ from SimplicialThickening.Path.le (a.obj 0)))).elim
  exact tails w w' (i := i) (j := j)
    (((SimplicialThickening.functor (act (seam n))).map _ _).app t a) _ _

theorem arm_pull (w : Side f T n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : V.{u} m) :
    arm (w.pull (turn θ)) x = induced θ ≫ arm w (act θ x) := by
  apply NatTrans.ext
  funext t a
  exact value_pull w (d := 1) θ (at_mid w) (at_mid _) a (clock _ 0)

theorem track_pull (w : Side f T n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : V.{u} m) :
    track (w.pull (turn θ)) x = (induced θ ▷ Δ[1]) ≫ track w (act θ x) := by
  apply NatTrans.ext
  funext t a
  exact value_pull w (d := 0) θ (at_src w) (at_src _) a.1 a.2

end GLCFoundations.CoherentNerve.Span
