import GLCSpanUnderVertex

/-! # Adjoining a final vertex to a coherent simplex

Use the given coherent functor on the old vertices. Only the maps
ending at the new vertex need to be prescribed. -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {F G Z P T : C} {f : F ⟶ G} {g : F ⟶ Z}

structure Apex (D : (SimplicialNerve C) _⦋n+1⦌) (T : C) where
  val : ∀ i : V.{u} n, leg i ⟶ sHom (D.obj (pt (old i))) T
  comp : ∀ {i j : V.{u} n} {t} (p : (paths (old i) (old j)).obj t) (a : (leg j).obj t),
    i < j → (val i).app t (Right.join p a) =
      (sHomComp _ _ _).app t ((D.map _ _).app t p,(val j).app t a)

namespace Apex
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

variable {D : (SimplicialNerve C) _⦋n+1⦌} (a : Apex D T)

private def obj (D : (SimplicialNerve C) _⦋n+1⦌) (T : C) (x : V.{u} (n+1)) : C :=
  if x = endPt n then T else D.obj (pt x)

private theorem lo (i : V.{u} n) : obj D T (old i) = D.obj (pt (old i)) := if_neg (old_ne _)
private theorem hi : obj D T (endPt n) = T := if_pos rfl

private def table : ∀ x y : V.{u} (n+1), paths x y ⟶ sHom (obj D T x) (obj D T y) :=
  byPt (fun i => ∀ j, paths i j ⟶ sHom (obj D T i) (obj D T j))
    (byPt (fun j => paths (endPt n) j ⟶ sHom (obj D T (endPt n)) (obj D T j))
      (ident _) (fun j => impossible j _))
    (fun i => byPt (fun j => paths (old i) j ⟶ sHom (obj D T (old i)) (obj D T j))
      (a.val i ≫ relabel (lo i).symm hi.symm)
      (fun j => D.map _ _ ≫ relabel (lo i).symm (lo j).symm))

private theorem old_val (i j : V.{u} n) (p : (paths (old i) (old j)).obj t) :
    (a.table (old i) (old j)).app t p =
      move (lo i).symm (lo j).symm ((D.map _ _).app t p) := by
  rw [table,byPt_old,byPt_old]
  rfl

private theorem leg_val (i : V.{u} n) (p : (leg i).obj t) :
    (a.table (old i) (endPt n)).app t p =
      move (lo i).symm hi.symm ((a.val i).app t p) := by
  rw [table,byPt_old,byPt_end]
  rfl

private theorem table_id (x : V.{u} (n+1)) :
    eId SSet (pt x) ≫ a.table x x = eId SSet (obj D T x) := by
  apply NatTrans.ext
  funext t p
  obtain ⟨i,rfl⟩|rfl := casesPt x
  · change (a.table _ _).app t _ = unit _ t
    rw [old_val]
    exact (congrArg (move _ _) (congrFun (NatTrans.congr_app (D.map_id (pt (old i))) t) p)).trans
      (move_unit _)
  rw [table,byPt_end,byPt_end]
  rfl

def build : (SimplicialNerve C) _⦋n+1⦌ where
  obj := obj D T
  map := a.table
  map_id := a.table_id
  map_comp i j k := by
    apply NatTrans.ext
    funext t b
    refine comp_of_strict (J := V.{u} (n+1)) _ a.table a.table_id i j k t b.1 b.2 ?_
    change ∀ (_ : (show V.{u} (n+1) from i) < j) (_ : (show V.{u} (n+1) from j) < k),
      (a.table i k).app t (Right.join b.1 b.2) =
        (sHomComp _ _ _).app t ((a.table i j).app t b.1,(a.table j k).app t b.2)
    intro hij hjk
    obtain ⟨i,rfl⟩|rfl := casesPt i
    · obtain ⟨j,rfl⟩|rfl := casesPt j
      · obtain ⟨k,rfl⟩|rfl := casesPt k
        · rw [old_val,old_val,old_val, ← move_comp]
          exact congrArg (move _ _) (congrFun (NatTrans.congr_app
            (D.map_comp (pt (old i)) (pt (old j)) (pt (old k))) t) b)
        rw [leg_val,old_val,leg_val,← move_comp,a.comp b.1 b.2 hij]
      exact (not_lt_of_ge (le_end k) hjk).elim
    exact (not_lt_of_ge (le_end j) hij).elim

theorem initial_eq : (SimplicialNerve C).map (initial n).op a.build =
    (SimplicialNerve C).map (initial n).op D := by
  apply nerve_ext (fun i => lo i)
  intro i j t p
  let b := ((SimplicialThickening.functor (act (initial n))).map (pt i) (pt j)).app t p
  change move (lo i) (lo j) ((a.table (old i) (old j)).app t b) = _
  rw [old_val]
  exact move_move _ _ _

theorem obj_last : a.build.obj (pt (endPt n)) = T := hi
theorem obj_old (i : V.{u} n) : a.build.obj (pt (old i)) = D.obj (pt (old i)) := lo i
theorem on_leg (i : V.{u} n) (p : (leg i).obj t) :
    move (a.obj_old i) a.obj_last ((a.build.map _ _).app t p) = (a.val i).app t p := by
  change move (lo i) hi ((a.table _ _).app t p) = _
  rw [leg_val]
  exact move_move _ _ _

private def shrink (n : ℕ) : V.{u} (n+1) →o V.{u} n where
  toFun i := ULift.up ⟨min i.down.val n, by omega⟩
  monotone' := fun x y h => min_le_min_right n (show x.down.val ≤ y.down.val from h)

private theorem shrink_old (i : V.{u} n) : shrink n (old i) = i := by
  apply ULift.ext
  apply Fin.ext
  exact min_eq_left (Nat.le_of_lt_succ i.down.isLt)

private theorem initial_surj (i j : V.{u} n) (a : (paths (old i) (old j)).obj t) :
    ∃ b : (paths i j).obj t,
      (((SimplicialThickening.functor (act (initial n))).map (pt i) (pt j)).app t b) = a := by
  refine ⟨(push (shrink n) (shrink_old i) (shrink_old j)).app t a, ?_⟩
  apply flags_ext
  intro l
  change old '' _ = _
  rw [push_set, Set.image_image]
  refine (Set.image_congr (g := id) ?_).trans (Set.image_id _)
  intro x hx
  obtain ⟨r,rfl⟩|rfl := casesPt x
  · rw [shrink_old]
    rfl
  exact (old_ne j (le_antisymm (le_end _) ((a.obj l).le_right _ hx))).elim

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

theorem ext_last {d e : (SimplicialNerve C) _⦋n+1⦌}
    (h : (SimplicialNerve C).map (initial n).op d = (SimplicialNerve C).map (initial n).op e)
    (u : d.obj (pt (endPt n)) = e.obj (pt (endPt n)))
    (v : ∀ (i : V.{u} n) (t) (p : (leg i).obj t)
      (b : d.obj (pt (old i)) = e.obj (pt (old i))),
      move b u ((d.map _ _).app t p) = (e.map _ _).app t p) : d = e := by
  have ho (i : V.{u} n) : d.obj (pt (old i)) = e.obj (pt (old i)) :=
    congrArg (fun z => z.obj (pt i)) h
  have ob (x : V.{u} (n+1)) : d.obj (pt x) = e.obj (pt x) := by
    obtain ⟨i,rfl⟩|rfl := casesPt x
    · exact ho i
    exact u
  apply nerve_ext ob
  intro i j t p
  obtain ⟨i,rfl⟩|rfl := casesPt i <;> obtain ⟨j,rfl⟩|rfl := casesPt j
  · obtain ⟨b,rfl⟩ := initial_surj i j p
    exact same_val (x := i) (y := j) h (ho i) (ho j) rfl rfl b
  · exact v i t p (ho i)
  · exact (old_ne j (le_antisymm (le_end _) (SimplicialThickening.Path.le (p.obj 0)))).elim
  rw [loop, loop, move_unit]

end Apex
end GLCFoundations.CoherentNerve.Span.Under
