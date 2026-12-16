import GLCRightFlags
/-! # Reconstructing the right mapping simplex from enriched flags -/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right
open Corner

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z : C} {n : ℕ} {t : SimplexCategoryᵒᵖ}

private def byPt (M : V.{u} (n+1) → Sort*) (h : M (endPt n)) (f : ∀ i, M (old i))
    (i : V.{u} (n+1)) : M i :=
  Fin.lastCases (motive := fun j => M (ULift.up j)) h (fun j => f (ULift.up j)) i.down

private theorem byPt_old (M : V.{u} (n+1) → Sort*) (h : M (endPt n))
    (f : ∀ i, M (old i)) (i : V.{u} n) : byPt M h f (old i) = f i := by
  unfold byPt
  exact Fin.lastCases_castSucc _

private theorem byPt_end (M : V.{u} (n+1) → Sort*) (h : M (endPt n))
    (f : ∀ i, M (old i)) : byPt M h f (endPt n) = h := by
  unfold byPt
  exact Fin.lastCases_last

private def label (X Y : C) (i : V.{u} (n+1)) := if i = endPt n then Y else X
omit [Category C] [SimplicialCategory C] in
private theorem lo (X Y : C) (i : V.{u} n) : label X Y (old i) = X := if_neg (old_ne i)
omit [Category C] [SimplicialCategory C] in
private theorem hi (X Y : C) (n : ℕ) : label X Y (endPt n) = Y := if_pos rfl

private def relabel {X' Y' : C} (hx : X = X') (hy : Y = Y') :
    sHom X Y ⟶ sHom X' Y' where
  app _ a := move hx hy a
  naturality _ _ θ := by funext a; exact move_map hx hy a θ

private def ident {S : SSet.{u}} (Z : C) : S ⟶ sHom Z Z :=
  ChosenFiniteProducts.toUnit _ ≫ eId SSet Z

private def impossible (i : V.{u} n) (S : SSet.{u}) : paths (endPt n) (old i) ⟶ S where
  app _ a := (old_ne i (le_antisymm (le_end _) (SimplicialThickening.Path.le (a.obj 0)))).elim
  naturality _ _ _ := by
    funext a
    exact (old_ne i (le_antisymm (le_end _) (SimplicialThickening.Path.le (a.obj 0)))).elim

variable (z : Family (sHom X Y) n)

private def maps : ∀ i j : V.{u} (n+1), paths i j ⟶ sHom (label X Y i) (label X Y j) :=
  byPt (fun i => ∀ j, paths i j ⟶ sHom (label X Y i) (label X Y j))
    (byPt (fun j => paths (endPt n) j ⟶ sHom (label X Y (endPt n)) (label X Y j))
      (ident _) (fun j => impossible j _))
    (fun i => byPt (fun j => paths (old i) j ⟶ sHom (label X Y (old i)) (label X Y j))
      (z.maps i ≫ relabel (lo X Y i).symm (hi X Y n).symm)
      (fun j => ident X ≫ relabel (lo X Y i).symm (lo X Y j).symm))

private theorem old_val (i j : V.{u} n) (a : (paths (old i) (old j)).obj t) :
    (maps z (old i) (old j)).app t a =
      move (lo X Y i).symm (lo X Y j).symm (unit X t) := by
  rw [maps, byPt_old, byPt_old]
  rfl

private theorem leg_val (i : V.{u} n) (a : (leg i).obj t) :
    (maps z (old i) (endPt n)).app t a =
      move (lo X Y i).symm (hi X Y n).symm ((z.maps i).app t a) := by
  rw [maps, byPt_old, byPt_end]
  rfl

private theorem move_unit {X' : C} (h : X = X') : move h h (unit X t) = unit X' t := by
  subst X'
  rfl

private theorem maps_id (i : V.{u} (n+1)) :
    eId SSet (pt i) ≫ maps z i i = eId SSet (label X Y i) := by
  apply NatTrans.ext
  funext t a
  obtain ⟨j,rfl⟩|rfl := casesPt i
  · change (maps z _ _).app t _ = unit _ t
    rw [old_val, move_unit]
  rw [maps, byPt_end, byPt_end]
  rfl

private def assemble : (SimplicialNerve C) _⦋n+1⦌ where
  obj := label X Y
  map := maps z
  map_id := maps_id z
  map_comp i j k := by
    apply NatTrans.ext
    funext t a
    refine comp_of_strict (J := V.{u} (n+1)) _ (maps z) (maps_id z) i j k t a.1 a.2 ?_
    change ∀ (_ : (show V.{u} (n+1) from i) < j) (_ : (show V.{u} (n+1) from j) < k),
      (maps z i k).app t (join a.1 a.2) =
        (sHomComp _ _ _).app t ((maps z i j).app t a.1, (maps z j k).app t a.2)
    intro hij hjk
    obtain ⟨i,rfl⟩|rfl := casesPt i
    · obtain ⟨j,rfl⟩|rfl := casesPt j
      · obtain ⟨k,rfl⟩|rfl := casesPt k
        · rw [old_val, old_val, old_val, ← move_comp]
          exact congrArg (move _ _) (congrFun (NatTrans.congr_app (e_id_comp SSet X X) t)
            (unit X t)).symm
        rw [leg_val, old_val, leg_val, ← move_comp, z.prepend]
        exact congrArg (move _ _) (congrFun (NatTrans.congr_app (e_id_comp SSet X Y) t)
          ((z.maps j).app t a.2)).symm
      exact (not_lt_of_ge (le_end k) hjk).elim
    exact (not_lt_of_ge (le_end j) hij).elim

private theorem nerve_ext {d e : (SimplicialNerve C) _⦋n⦌}
    (h : ∀ i : V.{u} n, d.obj (pt i) = e.obj (pt i))
    (k : ∀ (i j : V.{u} n) (t : SimplexCategoryᵒᵖ) (a : (paths i j).obj t),
      move (h i) (h j) ((d.map (pt i) (pt j)).app t a) = (e.map (pt i) (pt j)).app t a) :
    d = e := by
  refine EnrichedFunctor.ext _ h (fun i j => ?_)
  apply NatTrans.ext
  funext t a
  have aux {A B A' B' : C} (p : A = A') (q : B = B') (w : (sHom A B).obj t) :
      (eqToHom (congrArg₂ sHom p q)).app t w = move p q w := by
    subst A' B'
    rfl
  exact (aux (h i) (h j) _).trans (k i j t a)

def write : (hom X Y) _⦋n⦌ := by
  refine ⟨assemble z, ?_, ?_⟩
  · apply nerve_ext (fun i => lo X Y i)
    intro i j t a
    let b := ((SimplicialThickening.functor (act (initial n))).map (pt i) (pt j)).app t a
    change move (lo X Y i) (lo X Y j) ((maps z (old i) (old j)).app t b) = unit X t
    rw [old_val]
    exact move_move (lo X Y i).symm (lo X Y j).symm _
  · apply simplicialNerveVertices.injective
    exact hi X Y n

theorem read_write : read (write z) = z := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t a
  change move (lo X Y i) (hi X Y n) ((maps z (old i) (endPt n)).app t a) = _
  rw [leg_val]
  exact move_move (lo X Y i).symm (hi X Y n).symm _

private theorem end_val (s : (hom X Y) _⦋n⦌) (a : (paths (endPt.{u} n) (endPt n)).obj t) :
    (s.val.map (pt (endPt n)) (pt (endPt n))).app t a =
      unit (s.val.obj (pt (endPt n))) t := by
  have ha : a = unit (pt (endPt n)) t := by
    apply flags_ext
    intro l
    apply Set.ext
    intro i
    change i ∈ (a.obj l).I ↔ i = endPt n
    exact ⟨fun h => le_antisymm (le_end i) ((a.obj l).left_le _ h),
      fun h => h.symm ▸ (a.obj l).left⟩
  rw [ha]
  exact congrFun (NatTrans.congr_app (s.val.map_id (pt (endPt n))) t) PUnit.unit

theorem write_read (s : (hom X Y) _⦋n⦌) : write (read s) = s := by
  symm
  apply Subtype.ext
  have h (i : V.{u} (n+1)) : s.val.obj (pt i) = (write (read s)).val.obj (pt i) := by
    obtain ⟨x,rfl⟩|rfl := casesPt i
    · exact (obj_old s x).trans (lo X Y x).symm
    exact (obj_end s).trans (hi X Y n).symm
  apply nerve_ext h
  intro i j t a
  have aux {A B D E X Y : C} (p : A = X) (q : B = Y) (r : X = D) (w : Y = E)
      (b : (sHom A B).obj t) :
      move (p.trans r) (q.trans w) b = move r w (move p q b) := by
    subst A B D E
    rfl
  obtain ⟨i,rfl⟩|rfl := casesPt i <;> obtain ⟨j,rfl⟩|rfl := casesPt j
  · change _ = (maps (read s) (old i) (old j)).app t a
    rw [old_val, ← initial_value s i j a]
    exact aux (obj_old s i) (obj_old s j) (lo X Y i).symm (lo X Y j).symm _
  · change _ = (maps (read s) (old i) (endPt n)).app t a
    rw [leg_val]
    exact aux (obj_old s i) (obj_end s) (lo X Y i).symm (hi X Y n).symm _
  · exact (old_ne j (le_antisymm (le_end _) (SimplicialThickening.Path.le (a.obj 0)))).elim
  rw [end_val, end_val, move_unit]

/-- An isomorphism of simplicial sets, natural in the ordinal indexing the
right slice and expressed entirely in terms of the enriched Hom. -/
def flagsIso (X Y : C) : hom X Y ≅ SSet.uliftFunctor.{v}.obj (flags (sHom X Y)) where
  hom := comparison X Y
  inv := {
    app _ z := write z.down
    naturality := by
      intro i j θ
      funext a
      apply Function.LeftInverse.injective (fun s => write_read (n := j.unop.len)
        (X := X) (Y := Y) s)
      exact (read_write _).trans ((read_naturality (write a.down) (arr θ.unop)).trans
        (congrArg (Family.reindex _) (read_write _))).symm }
  hom_inv_id := by
    apply NatTrans.ext
    funext t s
    exact write_read (X := X) (Y := Y) (n := t.unop.len) s
  inv_hom_id := by
    apply NatTrans.ext
    funext t s
    exact congrArg ULift.up (read_write s.down)

end GLCFoundations.CoherentNerve.Right
