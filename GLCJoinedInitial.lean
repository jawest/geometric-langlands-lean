import GLCJoinedEntry
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

namespace Out
variable (z : (Out b d) _⦋n⦌)
abbrev raw : Data (stages F) (n+1) := z.val.val
theorem front : (raw z).pull (frontPt n) = b := z.val.property
theorem tail : (raw z).pull (drop n) = d.pull (zero n) := z.property
def cell : Cell (peak (apex d) n) (apex b) where
  val := (raw z).tip
  base := congrArg apex (front z)
  tail := by
    have e : d.tip = Right.point (apex d) := simplicialNerveVertices.injective rfl
    exact (congrArg ConeData.tip (tail z)).trans (congrArg (nerve.{u}.map (zero n).op) e)

theorem head (p : (link (first.{u} (n+1))).obj t) :
    (castTo _ (cell z).base).app t ((row (raw z) (first _)).app t p) = track b t := by
  have h := row_eq (front z) (i := first 0) (p := direct t) (cell z).base
  rw [row_pull] at h
  rw [show p = Cell.pushed (v := first 0) (frontPt n) (direct t) from (stem_unique p).trans (stem_unique _).symm]
  exact h

theorem low (p : (link i).obj t) :
    (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (start p)) = track d t := by
  have h := row_eq (tail z) (i := i) (p := p) ((cell z).node i)
  rw [row_pull,row_pull,single (Cell.pushed (zero n) p)] at h
  exact h

theorem high (p : (link i).obj t) :
    (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (finish p)) =
      (Times _ _ _).app t (track b t,((cell z).read.run i).app t p) := by
  have h : (Bridge.onTail (cell z).val (first _) (bump i)).app t (upPath p) =
      ((cell z).val.map _ _).app t p :=
    same_val (x := first _) (y := bump i) (tail_pad (a := (cell z).val))
      (bumped (cell z).val (first _)) (bumped (cell z).val (bump i)) rfl rfl p
  rw [Telescope.finish,suffix]
  erw [shift_times _ (cell z).base,head]
  exact congrArg (fun v => (Times _ _ _).app t (track b t,
    Right.move (cell z).base ((cell z).node i) v)) h

def display : Display b d n where
  x := (cell z).read.run
  sq i := Bridge.insert i ≫ row (raw z) (bump i) ≫ castTo _ ((cell z).node i)
  low := by
    intro i t p
    change (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (ins p _)) = _
    rw [ins_start,low]
  high := by
    intro i t p
    change (castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (ins p _)) = _
    rw [ins_finish]
    exact high z p
  join := by
    intro i j t p c
    rw [Port.law,peak_unit]
    exact Bridge.right_unit _
  trim := by
    intro i j t p c s
    change (castTo _ ((cell z).node j)).app t ((row (raw z) (bump j)).app t (ins (Right.join p c) s)) = _
    erw [ins_join,suffix,shift_times _ ((cell z).node i)]
    have e := Bridge.lift_tail_all (cell z) c
    rw [peak_unit] at e
    exact (congrArg (fun v => (Times _ _ _).app t
      ((castTo _ ((cell z).node i)).app t ((row (raw z) (bump i)).app t (ins p s)),v)) e).trans
        (right_id _)
end Out

end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

namespace Display
variable (w : Display b d n)
def port : Port (peak (apex d) n) (apex b) where
  run := w.x
  law := by
    intro i j t p c
    rw [peak_unit]
    exact (w.join p c).trans (Bridge.right_unit _).symm

def line : Corners F w.port.build.val :=
  Sums.casesHead (fun v => link v ⟶ maps (bar F) (atPt w.port.build.val v).val)
    ({app := fun t _ => track b t
      naturality := fun _ _ φ => funext fun _ => (track_nat b φ).symm})
    (fun i => separate i ≫ w.sq i)

theorem line_ins (p : (link i).obj t) (s : I.obj t) :
    (w.line (bump i)).app t (ins p s) = (w.sq i).app t (p,s) := by
  change (w.sq i).app t ((erase i).app t (ins p s),bit (ins p s)) = _
  rw [erase_ins,bit_ins]

theorem law : Law w.line := by
  intro i j t p q
  obtain rfl|⟨i,rfl⟩ := Span.split i <;> obtain rfl|⟨j,rfl⟩ := Span.split j
  · exact (right_id (track b t)).symm
  · rw [stem_unique (n := n) p]
    rw [← show ins q (clock t 1) = Right.join (stem n t) (upPath q) from ins_finish q,w.line_ins]
    exact w.high j t q
  · exact (not_le_of_gt (show first _ < bump i from Fin.succ_pos _)
      (SimplicialThickening.Path.le (q.obj 0))).elim
  rw [← recover p,← ins_join,w.line_ins,w.line_ins,w.trim]
  change _ = (Times _ (apex d) (apex d)).app t (_, (Bridge.onTail (peak (apex d) n) i j).app t q)
  rw [peak_unit]
  exact (right_id _).symm

abbrev data := Subsets.build (unfoldRows w.line w.law)

theorem seen : row w.data = w.line := by
  unfold row data
  rw [view_build]
  funext i
  exact represent.apply_symm_apply _

def realize : (Out b d) _⦋n⦌ := by
  refine ⟨⟨w.data,?_⟩,?_⟩
  · change w.data.pull (frontPt n) = b
    apply data_ext (c := w.data.pull (frontPt n)) (e := b) (simplicialNerveVertices.injective rfl)
    intro i t p
    have hi : i = first 0 := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
    subst i
    rw [row_pull,w.seen,single p]
    rfl
  change w.data.pull (drop n) = d.pull (zero n)
  have e : d.tip = Right.point (apex d) := simplicialNerveVertices.injective rfl
  apply data_ext (w.port.build.tail.trans (congrArg (nerve.{u}.map (zero n).op) e.symm))
  intro i t p
  rw [row_pull,w.seen,row_pull,single (Cell.pushed (zero n) p)]
  change (w.line (bump i)).app t (start p) = track d t
  rw [← ins_start,line_ins,w.low]

theorem realize_display : Out.display w.realize = w := by
  apply Display.ext
  · rfl
  funext i
  apply NatTrans.ext
  funext t u
  change (row w.data (bump i)).app t (ins u.1 u.2) = _
  rw [w.seen]
  exact w.line_ins u.1 u.2
end Display

end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

namespace Out
theorem injective {z w : (Out b d) _⦋n⦌} (h : display z = display w) : z = w := by
  have ec : cell z = cell w := Cell.injective (Port.ext (congrArg Display.x h))
  apply Subtype.ext
  apply Subtype.ext
  apply data_ext (c := raw z) (e := raw w) (congrArg Cell.val ec)
  intro i t p
  obtain rfl|⟨i,rfl⟩ := Span.split i
  · exact uncast (cell z).base (cell w).base _ _ _ ((head z p).trans (head w p).symm)
  rw [← recover p]
  exact uncast ((cell z).node i) ((cell w).node i) _ _ _
    (congrArg (fun u : Display b d n => (u.sq i).app t ((erase i).app t p,bit p)) h)

variable (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
theorem x_map {v : V.{u} m} (p : (link v).obj t) :
    ((display ((Out b d).map θ.op z)).x v).app t p =
      ((display z).x (act θ v)).app t (Cell.pushed θ p) := rfl

theorem sq_map {v : V.{u} m} (p : (link v).obj t) (s : I.obj t) :
    ((display ((Out b d).map θ.op z)).sq v).app t (p,s) =
      ((display z).sq (act θ v)).app t (Cell.pushed θ p,s) := by
  change (castTo _ ((cell z).node (act θ v))).app t
    ((row ((raw z).pull (Span.shift θ)) (bump v)).app t (ins p s)) = _
  rw [row_pull,ins_push]
  rfl
end Out

end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

def post (b : Data (stages F) 0) (Y : Kan.{u}) :
    sHom (apex b) Y ⟶ maps (bar F) Y.val where
  app t y := (Times _ _ _).app t (track b t,y)
  naturality := by
    intro t r f
    funext y
    refine Eq.trans ?_ (congrFun ((Times (bar F) (apex b) Y).naturality f) (track b t,y))
    exact congrArg (fun w => (Times _ (apex b) Y).app r (w,(sHom (apex b) Y).map f y))
      (track_nat b f).symm

abbrev target (d : Data (stages F) 0) := track d (op ⦋0⦌)
abbrev Fiber (b d : Data (stages F) 0) := pathFiber (post b (apex d)) (target d)
abbrev proj (b d : Data (stages F) 0) := Span.Under.baseMap (post b (apex d)) (target d)
abbrev routeMap (b d : Data (stages F) 0) := pathMap (post b (apex d)) (target d)
abbrev movie (a : P ⟶ Fiber b d) := run (a ≫ routeMap b d)

theorem movie_pre (a : P ⟶ Fiber b d) (u : Q ⟶ P) :
    movie (u ≫ a) = (u ▷ I) ≫ movie a := by
  rw [movie,Category.assoc,run_pre]

theorem movie_zero (a : P ⟶ Fiber b d) (p : P.obj t) :
    (movie a).app t (p,clock t 0) = track d t := by
  have h : endpoint P 0 ≫ movie a = Span.Under.fixed (target d) P := by
    rw [movie,run_eval,Category.assoc,routeMap,← run_eval,Bridge.Factor.start_value]
    rfl
  exact (congrFun (NatTrans.congr_app h t) p).trans (track_nat d (zero t.unop.len).op)

theorem movie_one (a : P ⟶ Fiber b d) (p : P.obj t) :
    (movie a).app t (p,clock t 1) =
      (Times _ _ _).app t (track b t,(a ≫ proj b d).app t p) := by
  have h : endpoint P 1 ≫ movie a = (a ≫ proj b d) ≫ post b (apex d) := by
    rw [movie,run_eval,Category.assoc,routeMap,← run_eval,Bridge.Factor.end_value,Category.assoc]
  exact congrFun (NatTrans.congr_app h t) p

namespace Display
variable (w : Display b d n)
def window (i : V.{u} n) : link i ⟶ Fiber b d :=
  pairPath _ _ (w.x i) (w.sq i)
    (NatTrans.ext (funext fun t => funext fun p =>
      (w.low i t p).trans (track_nat d (zero t.unop.len).op).symm))
    (NatTrans.ext (funext fun t => funext fun p => w.high i t p))

theorem window_proj (i) : w.window i ≫ proj b d = w.x i := pairPath_base _ _ _ _ _ _
theorem window_movie (i) : movie (w.window i) = w.sq i := pairPath_run _ _ _ _ _ _

theorem along {v : Display b d m} {j : V.{u} m}
    (g : P ⟶ link i) (h : P ⟶ link j)
    (x : ∀ t (p : P.obj t), (w.x i).app t (g.app t p) = (v.x j).app t (h.app t p))
    (s : ∀ t (p : P.obj t) r, (w.sq i).app t (g.app t p,r) = (v.sq j).app t (h.app t p,r)) :
    g ≫ w.window i = h ≫ v.window j := by
  apply path_ext
  · rw [Category.assoc,Category.assoc]
    change g ≫ w.window i ≫ proj b d = h ≫ v.window j ≫ proj b d
    rw [window_proj,window_proj]
    exact NatTrans.ext (funext fun t => funext fun p => x t p)
  change movie _ = movie _
  rw [movie_pre,movie_pre,window_movie,window_movie]
  exact NatTrans.ext (funext fun t => funext fun p => s t p.1 p.2)
end Display

end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

def Display.chart (w : Display b d n) : Chart (Fiber b d) n where
  val := w.window
  law i j := w.along (v := w) (Bridge.concat i j) (Bridge.shorter i j)
    (fun _ p => w.join p.1 p.2) (fun _ p => w.trim p.1 p.2)

def fromChart (c : Chart (Fiber b d) n) : Display b d n where
  x i := c.val i ≫ proj b d
  sq i := movie (c.val i)
  low := fun i _ p => movie_zero (c.val i) p
  high := fun i _ p => movie_one (c.val i) p
  join := by
    intro i j t p q
    exact congrArg ((proj b d).app t) (congrFun (NatTrans.congr_app (c.law i j) t) (p,q))
  trim := by
    intro i j t p q s
    have e := congrArg movie (c.law i j)
    rw [movie_pre,movie_pre] at e
    exact congrFun (NatTrans.congr_app e t) ((p,q),s)

theorem display_chart (c : Chart (Fiber b d) n) : (fromChart c).chart = c := by
  apply Chart.ext
  funext i
  apply path_ext
  · exact (fromChart c).window_proj i
  exact (fromChart c).window_movie i

theorem back_chart (w : Display b d n) : fromChart w.chart = w :=
  Display.ext (funext w.window_proj) (funext w.window_movie)

def charts (b d : Data (stages F) 0) (n : ℕ) :
    (Out b d) _⦋n⦌ ≃ Chart (Fiber b d) n where
  toFun z := (Out.display z).chart
  invFun c := (fromChart c).realize
  left_inv z := by
    apply Out.injective
    rw [Display.realize_display,back_chart]
  right_inv c := by dsimp only; rw [Display.realize_display,display_chart]

theorem chart_map (z : (Out b d) _⦋n⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    (charts b d m ((Out b d).map θ.op z)).val i =
    Bridge.reindex θ i ≫ (charts b d n z).val (act θ i) := by
  exact Display.along (Out.display ((Out b d).map θ.op z)) (v := Out.display z)
    (𝟙 (link i)) (Bridge.reindex θ i)
    (fun _ p => Out.x_map z θ p) (fun _ p s => Out.sq_map z θ p s)

end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

open Bridge (tick tick_join tick_const tick_push)
def moveChart (H : Fiber b d ⊗ I ⟶ Fiber b d) (c : Chart (Fiber b d) n) (τ : Bridge.Time.{u} n) :
    Chart (Fiber b d) n where
  val i := {
    app t p := H.app t ((c.val i).app t p,tick τ p)
    naturality := by
      intro t s φ
      funext p
      refine Eq.trans ?_ (congrFun (H.naturality φ) ((c.val i).app t p,tick τ p))
      exact congrArg (fun z => H.app s (z,tick τ ((link i).map φ p)))
        (congrFun ((c.val i).naturality φ) p) }
  law := by
    intro i j
    apply NatTrans.ext
    funext t p
    have e : (c.val j).app t (Right.join p.1 p.2) = (c.val i).app t p.1 :=
      congrFun (NatTrans.congr_app (c.law i j) t) p
    change H.app t ((c.val j).app t (Right.join p.1 p.2),tick τ (Right.join p.1 p.2)) = _
    rw [e,tick_join]
    rfl

def constant (e : 𝟙_ SSet ⟶ Fiber b d) (n : ℕ) : Chart (Fiber b d) n where
  val _ := ChosenFiniteProducts.toUnit _ ≫ e
  law _ _ := rfl

def center (e : 𝟙_ SSet ⟶ Fiber b d) : 𝟙_ SSet ⟶ Out b d where
  app t _ := (charts b d _).symm (constant e t.unop.len)
  naturality := by
    intro t s φ
    funext z
    apply (charts b d s.unop.len).injective
    apply Chart.ext
    funext i
    change ((charts b d _) ((charts b d _).symm (constant e _))).val i =
      (charts b d _ ((Out b d).map (arr φ.unop).op _)).val i
    rw [Equiv.apply_symm_apply,chart_map,Equiv.apply_symm_apply]
    rfl

set_option maxHeartbeats 700000 in
def deformation (H : Fiber b d ⊗ I ⟶ Fiber b d) : Out b d ⊗ I ⟶ Out b d where
  app t z := (charts b d _).symm (moveChart H (charts b d t.unop.len z.1) z.2)
  naturality := by
    intro t s φ
    funext z
    let θ := arr φ.unop
    apply (charts b d s.unop.len).injective
    apply Chart.ext
    funext i
    change (charts b d _ ((charts b d _).symm
      (moveChart H (charts b d s.unop.len ((Out b d).map θ.op z.1)) (I.map θ.op z.2)))).val i =
      (charts b d s.unop.len ((Out b d).map θ.op ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z.1) z.2)))).val i
    rw [Equiv.apply_symm_apply,chart_map,Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext q p
    change H.app q (((charts b d s.unop.len ((Out b d).map θ.op z.1)).val i).app q p,
      tick (I.map θ.op z.2) p) = _
    rw [chart_map,tick_push]
    rfl

set_option maxHeartbeats 600000 in
theorem shrinks (h : Reflection.contracts (Fiber b d)) : Cylinder.Shrinks (Out b d) := by
  obtain ⟨e,H,h0,h1⟩ := h
  refine ⟨center e,deformation H,?_,?_⟩
  · intro t z
    apply (charts b d t.unop.len).injective
    change charts b d t.unop.len ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z) (Span.clock t 0))) = _
    rw [Equiv.apply_symm_apply]
    apply Chart.ext
    funext i
    apply NatTrans.ext
    funext s p
    change H.app s (_,tick (Span.clock _ 0) p) = _
    rw [tick_const]
    exact congrFun (NatTrans.congr_app h1 s) _
  intro t z
  apply (charts b d t.unop.len).injective
  change charts b d t.unop.len ((charts b d t.unop.len).symm (moveChart H (charts b d t.unop.len z) (Span.clock t 1))) =
    charts b d t.unop.len ((charts b d t.unop.len).symm (constant e t.unop.len))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  apply Chart.ext
  funext i
  apply NatTrans.ext
  funext s p
  change H.app s (_,tick (Span.clock _ 1) p) = _
  rw [tick_const]
  exact congrFun (NatTrans.congr_app h0 s) _


end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

variable (F)
abbrev origin := spread (into F) (overEdge (𝟙 (union F)))

theorem evaluated (x : (bar F).obj t) :
    (Spaces.eval _ (small F)).app t (x,track (origin F) t) =
      (project F).app t x := by
  obtain ⟨p,d,i,x,u,rfl⟩ := onto x
  unfold track row origin spread
  rw [view_build]
  refine (collect_at _ d i x u (direct t)).trans ?_
  change (Spaces.eval (atStage F (d.obj i.down)) (small F)).app t
    (x,(Bridge.pre ((into F).ι.app (d.obj i.down)) (union F)).app t
      (((singleCell (overEdge (𝟙 (union F)))).read.run (first 0)).app t (direct t))) = _
  erw [overEdge_read,apply_pre]
  exact eval_arrow (((into F).ι.app (d.obj i.down)) ≫ 𝟙 _) x

theorem post_eq (Y : Kan.{u}) :
    post (origin F) Y = index F Y.val := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  ext t ⟨x,y⟩ : 2
  refine (eval_comp (X := bar F) (Y := small F) (Z := Y.val)
    x (track (origin F) t) y).trans (Eq.trans ?_ (ev_rest (project F) x y).symm)
  rw [evaluated]

end Joined
end GLCFoundations.Spaces.Subsets

namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Joined
open Resolution (gate gate_send gate_pre gate_zero gate_one trim cap cap_old cap_front cap_trim cap_end cap_res test nat ev_curry ev_rest)

variable {J : Type u} {F : Cover J}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

variable (F)

/-- No support condition on the target vertex or its tracks. -/
theorem fiber_contract (d : Data (stages F) 0) :
    Reflection.contracts (Fiber (origin F) d) := by
  letI := locally_kan (apex (origin F)) (apex d)
  letI := (apex d).kan
  letI := internal_kan (bar F) (apex d).val
  apply Bridge.Factor.contracts
  rw [post_eq]
  exact equiv F (apex d).val

theorem initial :
    IsColimitVertex (diagram (stages F)) (origin F) := by
  letI := Spaces.quasicategory.{u}
  letI := Assembly.under_quasi (diagram (stages F))
  exact Transport.initial_of_left (fun d => shrinks (fiber_contract F d))

end Joined
end GLCFoundations.Spaces.Subsets
