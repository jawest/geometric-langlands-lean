import GLCRightMapping
/-! # Reading enriched path cubes from a right mapping simplex -/

open CategoryTheory Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right
open Corner

variable {C : Type v} [Category.{u} C] [SimplicialCategory C]
  {X Y Z X' Y' Z' : C} {n m : ℕ} {t : SimplexCategoryᵒᵖ}

abbrev point (X : C) : (SimplicialNerve C) _⦋0⦌ := simplicialNerveVertices.symm X
abbrev hom (X Y : C) := space (point X) (point Y)
abbrev unit (X : C) (t : SimplexCategoryᵒᵖ) := (eId SSet X).app t PUnit.unit

def move (hx : X = X') (hy : Y = Y') (x : (sHom X Y).obj t) : (sHom X' Y').obj t := by
  subst X' Y'
  exact x

theorem move_map (hx : X = X') (hy : Y = Y') (x : (sHom X Y).obj t)
    {s : SimplexCategoryᵒᵖ} (θ : t ⟶ s) :
    move hx hy ((sHom X Y).map θ x) = (sHom X' Y').map θ (move hx hy x) := by
  subst X' Y'
  rfl

theorem move_comp (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    (x : (sHom X Y).obj t) (y : (sHom Y Z).obj t) :
    move hx hz ((sHomComp X Y Z).app t (x,y)) =
      (sHomComp X' Y' Z').app t (move hx hy x, move hy hz y) := by
  subst X' Y' Z'
  rfl

theorem move_move (hx : X = X') (hy : Y = Y') (x : (sHom X Y).obj t) :
    move hx.symm hy.symm (move hx hy x) = x := by
  subst X' Y'
  rfl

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

variable (s : (hom X Y) _⦋n⦌)

theorem obj_old (i : V.{u} n) : s.val.obj (pt (old i)) = X :=
  congrArg (fun a => a.obj (pt i)) s.property.1

theorem obj_end : s.val.obj (pt (endPt n)) = Y :=
  congrArg (fun a => a.obj (pt (first 0))) s.property.2

theorem initial_value (i j : V.{u} n) (a : (paths (old i) (old j)).obj t) :
    move (obj_old s i) (obj_old s j) ((s.val.map (pt (old i)) (pt (old j))).app t a) =
      unit X t := by
  obtain ⟨b,rfl⟩ := initial_surj i j a
  have aux (d e : (SimplicialNerve C) _⦋n⦌) (h : d = e) :
      move (congrArg (fun z => z.obj (pt i)) h) (congrArg (fun z => z.obj (pt j)) h)
        ((d.map (pt i) (pt j)).app t b) = (e.map (pt i) (pt j)).app t b := by
    subst e
    rfl
  exact aux _ _ s.property.1

/-- Read every mixed interval of the actual coherent simplex. -/
def read : Family (sHom X Y) n where
  maps i := {
    app t a := move (obj_old s i) (obj_end s) ((s.val.map (pt (old i)) (pt (endPt n))).app t a)
    naturality := by
      intro t t' θ
      funext a
      exact (congrArg (move (obj_old s i) (obj_end s))
        (congrFun ((s.val.map (pt (old i)) (pt (endPt n))).naturality θ) a)).trans
          (move_map _ _ _ θ) }
  prepend i j t a b := by
    have e := congrFun (NatTrans.congr_app (s.val.map_comp (pt (old i))
      (pt (old j)) (pt (endPt n))) t) (a,b)
    change (s.val.map _ _).app t (join a b) = (sHomComp _ _ _).app t
      ((s.val.map _ _).app t a, (s.val.map _ _).app t b) at e
    dsimp only
    rw [e, move_comp _ (obj_old s j), initial_value]
    exact congrFun (NatTrans.congr_app (e_id_comp SSet X Y) t) _

private theorem pushed_value {J L : Type u} [LinearOrder J] [LinearOrder L]
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening L) C) (f : J →o L)
    {i j : J} {i' j' : L} (hi : f i = i') (hj : f j = j')
    (h : F.obj (pt (f i)) = X) (k : F.obj (pt (f j)) = Y)
    (h' : F.obj (pt i') = X) (k' : F.obj (pt j') = Y) (a : (paths i j).obj t) :
    move h k ((F.map _ _).app t (((SimplicialThickening.functor f).map (pt i) (pt j)).app t a)) =
      move h' k' ((F.map _ _).app t ((push f hi hj).app t a)) := by
  subst i' j'
  rfl

theorem read_naturality (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    read ((hom X Y).map θ.op s) = Family.reindex θ (read s) := by
  apply Family.ext
  funext i
  apply NatTrans.ext
  funext t a
  exact pushed_value s.val (act (extend θ)) (act_old θ i) (act_end θ)
    (obj_old ((hom X Y).map θ.op s) i) (obj_end ((hom X Y).map θ.op s))
    (obj_old s (act θ i)) (obj_end s) a

/-- Comparison from the genuine right mapping space to the diagram of
enriched path cubes. The lift accounts for the universe of objects. -/
def comparison (X Y : C) : hom X Y ⟶ SSet.uliftFunctor.{v}.obj (flags (sHom X Y)) where
  app _ z := ULift.up (read z)
  naturality _ _ θ := by
    funext z
    exact congrArg ULift.up (read_naturality z (arr θ.unop))

end GLCFoundations.CoherentNerve.Right
