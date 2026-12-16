import GLCSpanRoutes

/-! # Read both legs and the whole interval of each coherent triangle
in every dimension of the fixed-vertex cocone space. -/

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

abbrev Side (f : F ⟶ G) (T : C) (n : ℕ) := Wing (edge f) (point T) n
abbrev Data (f : F ⟶ G) (g : F ⟶ Z) (T : C) (n : ℕ) := Pair (edge f) (edge g) (point T) n

variable (w : Side f T n)

theorem at_src : w.val.obj (pt (src n)) = F :=
  congrArg (fun z => z.obj (edgePoint 0)) w.front

theorem at_mid : w.val.obj (pt (mid n)) = G :=
  congrArg (fun z => z.obj (edgePoint 1)) w.front

theorem at_tag (i : V.{u} n) : w.val.obj (pt (tag i)) = T :=
  congrArg (fun z => z.obj (pt (flip i))) w.back

theorem same_val {x y : V.{u} n} {X Y : C} {d e : (SimplicialNerve C) _⦋n⦌}
    (p : d = e) (hx : d.obj (pt x) = X) (hy : d.obj (pt y) = Y)
    (hx' : e.obj (pt x) = X) (hy' : e.obj (pt y) = Y) (a : (paths x y).obj t) :
    move hx hy ((d.map (pt x) (pt y)).app t a) = move hx' hy' ((e.map (pt x) (pt y)).app t a) := by
  subst e
  rfl

theorem on_base :
    move (at_src w) (at_mid w) ((w.val.map (pt (src n)) (pt (mid n))).app t (stem n t)) =
      (eHomEquiv SSet f).app t PUnit.unit :=
  same_val (x := first 1) (y := last 1) w.front (at_src w) (at_mid w) rfl rfl (direct t)

theorem on_block (p : (paths (old i) (old j)).obj t) :
    move (at_tag w j) (at_tag w i) ((w.val.map (pt (tag j)) (pt (tag i))).app t (block p)) =
      unit T t :=
  same_val (x := flip j) (y := flip i) w.back (at_tag w j) (at_tag w i) rfl rfl (backward p)

def value {X : C} {d : Fin 2} (e : w.val.obj (pt (pos n d)) = X)
    (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t) : (sHom X T).obj t :=
  move e (at_tag w i) ((w.val.map (pt (pos n d)) (pt (tag i))).app t (route d a b))

theorem value_map {X : C} {d : Fin 2} (e : w.val.obj (pt (pos n d)) = X)
    (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t) (θ : t ⟶ s) :
    value w e ((leg i).map θ a) (Δ[1].map θ b) = (sHom X T).map θ (value w e a b) := by
  have h : route d ((leg i).map θ a) (Δ[1].map θ b) =
      (paths (pos n d) (tag i)).map θ (route d a b) := flags_ext (fun _ => rfl)
  unfold value
  rw [h]
  exact (congrArg (move e (at_tag w i)) (congrFun
    ((w.val.map (pt (pos n d)) (pt (tag i))).naturality θ) (route d a b))).trans
      (move_map _ _ _ θ)

theorem value_join {X : C} {d : Fin 2} (e : w.val.obj (pt (pos n d)) = X)
    (p : (paths (old i) (old j)).obj t) (a : (leg j).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    value w e (Right.join p a) b = value w e a b := by
  have h := congrFun (NatTrans.congr_app (w.val.map_comp (pt (pos n d))
    (pt (tag j)) (pt (tag i))) t) (route d a b,block p)
  change (w.val.map _ _).app t (Right.join (route d a b) (block p)) =
    (sHomComp _ _ _).app t ((w.val.map _ _).app t (route d a b),(w.val.map _ _).app t (block p)) at h
  rw [value, route_join, h, move_comp _ (at_tag w j), on_block]
  exact congrFun (NatTrans.congr_app (e_comp_id SSet X T) t) _

private theorem pushed {x y : V.{u} (m+2)} {x' y' : V.{u} (n+2)} {X Y : C} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (hx : action θ x = x') (hy : action θ y = y')
    (e : (w.pull (turn θ)).val.obj (pt x) = X) (e' : (w.pull (turn θ)).val.obj (pt y) = Y)
    (h : w.val.obj (pt x') = X) (h' : w.val.obj (pt y') = Y) (a : (paths x y).obj t) :
    move e e' (((w.pull (turn θ)).val.map (pt x) (pt y)).app t a) =
      move h h' ((w.val.map (pt x') (pt y')).app t ((push (action θ) hx hy).app t a)) := by
  subst x' y'
  rfl

theorem value_pull {X : C} {d : Fin 2} (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (e : w.val.obj (pt (pos n d)) = X) (e' : (w.pull (turn θ)).val.obj (pt (pos m d)) = X)
    {x : V.{u} m} (a : (leg x).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    value (w.pull (turn θ)) e' a b = value w e ((induced θ).app t a) b := by
  unfold value
  rw [pushed w θ (action_pos θ d) (action_tag θ x) _ _ e (at_tag w _), route_natural]

def arm (i : V.{u} n) : leg i ⟶ sHom G T where
  app t a := value w (d := 1) (at_mid w) a (clock t 0)
  naturality _ _ θ := by funext a; exact value_map w (d := 1) (at_mid w) a (clock _ 0) θ

def track (i : V.{u} n) : leg i ⊗ Δ[1] ⟶ sHom F T where
  app _ b := value w (d := 0) (at_src w) b.1 b.2
  naturality _ _ θ := by funext b; exact value_map w (d := 0) (at_src w) b.1 b.2 θ

theorem track_end (a : (leg i).obj t) :
    (track w i).app t (a, clock t 1) =
      (sHomComp F G T).app t ((eHomEquiv SSet f).app t PUnit.unit,(arm w i).app t a) := by
  have h := congrFun (NatTrans.congr_app (w.val.map_comp (pt (src n))
    (pt (mid n)) (pt (tag i))) t) (stem n t,route 1 a (clock t 0))
  change (w.val.map _ _).app t (Right.join (stem n t) (route 1 a (clock t 0))) =
    (sHomComp _ _ _).app t ((w.val.map _ _).app t (stem n t),
      (w.val.map _ _).app t (route 1 a (clock t 0))) at h
  change value w (d := 0) (at_src w) a (clock t 1) = _
  erw [value, route_end, h, move_comp _ (at_mid w), on_base]
  rfl

theorem track_shared (z : Data f g T n) (a : (leg i).obj t) :
    (track z.left i).app t (a, clock t 0) = (track z.right i).app t (a, clock t 0) := by
  change value z.left (d := 0) (at_src z.left) a (clock t 0) =
    value z.right (d := 0) (at_src z.right) a (clock t 0)
  rw [value, value, route_start]
  exact same_val (x := first (n+1)) (y := ULift.up i.down.rev.succ) z.shared (at_src z.left) (at_tag z.left i)
    (at_src z.right) (at_tag z.right i) (diagonal a)

end GLCFoundations.CoherentNerve.Span
