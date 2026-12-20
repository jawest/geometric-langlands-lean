import GLCJoinedEquiv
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
variable {J : Type u} (F : Cover J)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}


variable {F} {P Q X Y : SSet.{u}} {Z W : Kan.{u}}
open MonoidalClosed (curry uncurry comp)

def value (b : Tracks (stages F) Z P) (p : P.obj t) (z : Token F t) : Z.val.obj t :=
  (Spaces.eval _ Z.val).app t (back F (z.d.obj z.i.down) z.x,
    (b.run z.d z.i).app t (z.u,p))

theorem sound (b : Tracks (stages F) Z P) (p : P.obj t) {x y : Token F t} (h : Rel x y) :
    value b p x = value b p y := by
  cases h with
  | change d f i u x h =>
    dsimp only [value]
    rw [b.pull]; rfl
  | pre d a u x h =>
    dsimp only [value]
    rw [b.prepend]
    unfold Bridge.pre
    rw [ev_rest]
    exact congrArg (fun z => (Spaces.eval _ Z.val).app t (z,(b.run d _).app t (u,p))) (h.raise (climb d a))

def realize (b : Tracks (stages F) Z P) : bar F ⊗ P ⟶ Z.val where
  app _ z := Quot.lift (value b z.2) (fun _ _ => sound b z.2) z.1
  naturality := by
    intro t r f
    funext ⟨x,p⟩
    obtain ⟨z,rfl⟩ := gen_surj x
    change value b (P.map f p) (z.pull f) = Z.val.map f (value b p z)
    simp only [value,Token.pull]
    refine Eq.trans ?_ (congrFun ((Spaces.eval _ Z.val).naturality f)
      (back F (z.d.obj z.i.down) z.x,(b.run z.d z.i).app t (z.u,p)))
    simp only [types_comp_apply]
    apply congrArg ((Spaces.eval (atStage F (z.d.obj z.i.down)) Z.val).app r)
    exact Prod.ext
      (z.h.back_map f)
      (congrFun ((b.run z.d z.i).naturality f) (z.u,p))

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
variable {J : Type u} (F : Cover J)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}


variable {F} {P Q X Y : SSet.{u}} {Z W : Kan.{u}}
open MonoidalClosed (curry uncurry comp)

def feed (F : Cover J) (d : Word J p) (i : V.{u} p)
    (x : (atStage F (d.obj i.down)).obj t) (v : (Right.leg i).obj t) :
    (bar F).obj t :=
  gen ⟨p,d,i,v,(enter F _).app t x,here _ x⟩

theorem feed_pre (d : Word J p) (a : (paths i' i).obj t) (v : (Right.leg i).obj t)
    (x : (atStage F (d.obj i'.down)).obj t) :
    feed F d i' x (Right.join (before a) v) =
      feed F d i ((up F (climb d a)).app t x) v := by
  refine (Quot.sound (Rel.pre d a v _ (here _ x))).trans ?_
  exact congrArg gen (tok_eq rfl rfl
    (congrFun (NatTrans.congr_app (step F (homOfLE (climb d a))) t) x).symm)

def injectAt (F : Cover J) (P : SSet.{u}) (d : Word J p) (i : V.{u} p) :
    (atD (stages F) d i).val ⊗ (Right.leg i ⊗ P) ⟶ bar F ⊗ P where
  app _ z := (feed F d i z.1 z.2.1,z.2.2)
  naturality := by
    intro t r f
    funext z
    exact Prod.ext (congrArg gen (tok_eq rfl rfl
      (congrFun ((enter F (d.obj i.down)).naturality f) z.1))) rfl

def decode (g : bar F ⊗ P ⟶ Z.val) : Tracks (stages F) Z P where
  run d i := curry (injectAt F P d i ≫ g)
  prepend := by
    intro p d i i' t a u v
    apply test
    intro r f x
    change (Spaces.eval _ Z.val).app r (x,(sHom (atD (stages F) d i') Z).map f _) =
      (Spaces.eval _ Z.val).app r (x,(sHom (atD (stages F) d i') Z).map f _)
    rw [nat,nat,nat,ev_curry,Bridge.pre,ev_rest,ev_curry]
    exact congrArg (fun w => g.app r (w,P.map f v))
      (feed_pre d ((paths i' i).map f a) ((Right.leg i).map f u) x)
  pull := by
    intro p q d θ i t u v
    apply test
    intro r f x
    rw [nat,nat,ev_curry,ev_curry]
    change g.app r (feed F (res d θ) i x ((Right.leg i).map f u),P.map f v) =
      g.app r (feed F d (act θ i) x ((Right.leg (act θ i)).map f (send θ u)),P.map f v)
    rw [send_nat]
    exact congrArg (fun w => g.app r (w,P.map f v))
      (Quot.sound (Rel.change d θ i ((Right.leg i).map f u) _ (here _ x)))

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
variable {J : Type u} (F : Cover J)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}


variable {F} {P Q X Y : SSet.{u}} {Z W : Kan.{u}}
open MonoidalClosed (curry uncurry comp)

theorem onto (y : (bar F).obj t) : ∃ (p : ℕ) (d : Word J p) (i : V.{u} p), ∃ x v,
    feed F d i x v = y := by
  obtain ⟨z,rfl⟩ := gen_surj y
  exact ⟨_,z.d,z.i,_,z.u,congrArg gen (tok_eq rfl rfl z.h.expand)⟩

def collect (b : Tracks (stages F) Z P) : P ⟶ maps (bar F) Z.val := curry (realize b)

theorem collect_at (b : Tracks (stages F) Z P) (d : Word J p) (i : V.{u} p)
    (x : (atStage F (d.obj i.down)).obj t) (u : (Right.leg i).obj t) (v : P.obj t) :
    (Spaces.eval _ Z.val).app t (feed F d i x u,(collect b).app t v) =
      (Spaces.eval _ Z.val).app t (x,(b.run d i).app t (u,v)) := by
  rw [collect,ev_curry]
  exact congrArg (fun a => (Spaces.eval _ Z.val).app t (a,(b.run d i).app t (u,v)))
    (F.inject _ _ (here _ x).expand)

theorem collect_decode (g : P ⟶ maps (bar F) Z.val) :
    collect (decode (Z := Z) (uncurry g)) = g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq]
  ext t ⟨x,v⟩ : 2
  obtain ⟨p,d,i,x,u,rfl⟩ := onto x
  refine (collect_at (decode (Z := Z) (uncurry g)) d i x u v).trans ?_
  dsimp only [decode]
  rw [ev_curry]
  rfl

theorem collect_inj : Function.Injective (collect (F := F) (Z := Z) (P := P)) := by
  intro b c h
  apply Tracks.ext
  funext p d i
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq,MonoidalClosed.uncurry_eq]
  ext t ⟨x,u,v⟩ : 2
  refine (collect_at b d i x u v).symm.trans ?_
  rw [h,collect_at]
  rfl

def represent : Tracks (stages F) Z P ≃ (P ⟶ maps (bar F) Z.val) where
  toFun := collect
  invFun g := decode (uncurry g)
  left_inv _ := collect_inj (collect_decode _)
  right_inv g := collect_decode g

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
variable {J : Type u} (F : Cover J)
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} q}


variable {F} {P Q X Y : SSet.{u}} {Z W : Kan.{u}}
open MonoidalClosed (curry uncurry comp)

open Bridge (atPt Cell onTail tail_pad bumped)
open CoherentNerve.Span (same_val)
variable {a : nerve.{u} _⦋n⦌} {v w : V.{u} n}
abbrev Times (X : SSet.{u}) (Z W : Kan.{u}) :
    maps X Z.val ⊗ sHom Z W ⟶ maps X W.val := comp X Z.val W.val

abbrev Corners (F : Cover J) (a : nerve.{u} _⦋n⦌) :=
  ∀ v : V.{u} n, link v ⟶ maps (bar F) (atPt a v).val

def Law (b : Corners F a) := ∀ {v w : V.{u} n} {t}
    (y : (link v).obj t) (x : (paths v w).obj t),
    (b w).app t (Right.join y (upPath x)) =
      (Times _ _ _).app t ((b v).app t y,(a.map _ _).app t x)

def rows (b : Grid (stages F) a) : Corners F a := fun v => collect (b.atVertex v)

theorem law (b : Grid (stages F) a) : Law (rows b) := by
  intro v w t y c
  apply test
  intro r f z
  obtain ⟨p,d,i,x,u,rfl⟩ := onto z
  rw [nat,nat]
  change (Spaces.eval _ _).app r (_, (collect (b.atVertex w)).app r (Right.join
    ((link v).map f y) (upPath ((paths _ _).map f c)))) =
    (Spaces.eval _ _).app r (_, (comp (bar F) (atPt a v).val (atPt a w).val).app r
      ((maps _ _).map f ((collect (b.atVertex v)).app t y),(sHom (atPt a v) (atPt a w)).map f ((a.map _ _).app t c)))
  rw [nat,nat,eval_comp,collect_at,collect_at,b.suffix]
  exact eval_comp _ _ _

def unfoldRows (b : Corners F a) (h : Law b) : Grid (stages F) a where
  atVertex j := (represent (Z := atPt a j)).symm (b j)
  suffix := by
    intro p d i v w t u y c
    let l (j) := (represent (Z := atPt a j)).symm (b j)
    have e (j) : collect (l j) = b j := represent.apply_symm_apply _
    apply test
    intro r f x
    rw [nat,nat]
    let z := (Right.leg i).map f u
    let s := (link v).map f y
    let q := (paths v w).map f c
    change (Spaces.eval _ _).app r (x, ((l w).run d i).app r (z,Right.join s (upPath q))) =
      (Spaces.eval _ _).app r (x, (comp (atD (stages F) d i).val (atPt a v).val (atPt a w).val).app r
        ((sHom (atD (stages F) d i) (atPt a v)).map f (((l v).run d i).app t (u,y)),(sHom (atPt a v) (atPt a w)).map f ((a.map _ _).app t c)))
    rw [nat,nat,eval_comp]
    erw [← collect_at (l w) d i x z (Right.join s (upPath q)),← collect_at (l v) d i x z s,e,e,h]
    exact eval_comp _ _ _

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

abbrev row (c : Data (stages F) n) := rows (view c)
abbrev apex (b : Data (stages F) 0) := atPt b.tip (first 0)
abbrev track (b : Data (stages F) 0) (t) := (row b (first 0)).app t (direct t)

theorem suffix (c : Data (stages F) n) (p : (link i).obj t) (x : (paths (bump i) (bump j)).obj t) :
    (row c j).app t (Right.join p x) =
      (Times _ _ _).app t ((row c i).app t p,(Bridge.onTail c.tip i j).app t x) := by
  obtain ⟨x,rfl⟩ := Sums.tail_surj x
  have h : (Bridge.onTail c.tip i j).app t (upPath x) = (c.tip.map _ _).app t x :=
    same_val (x := i) (y := j) (tail_pad (a := c.tip)) (bumped c.tip i) (bumped c.tip j) rfl rfl x
  rw [h]
  exact law (view c) p x

theorem row_pull (c : Data (stages F) n) (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m)
    (p : (link i).obj t) :
    (row (c.pull θ) i).app t p = (row c (act θ i)).app t (Cell.pushed θ p) := by
  apply test
  intro r f z
  obtain ⟨q,d,j,x,u,rfl⟩ := onto z
  rw [nat,nat]
  refine (collect_at _ d j x u _).trans (Eq.trans ?_ (collect_at _ d j x u _).symm)
  have h := read_natural c d (𝟙 ⦋q⦌) θ u ((link i).map f p)
  rw [send_id] at h
  exact congrArg (fun y => (Spaces.eval _ (atPt c.tip (act θ i)).val).app r (x,y)) h

def castTo (X : SSet.{u}) (e : Z = W) : maps X Z.val ⟶ maps X W.val :=
  eqToHom (congrArg (fun a : Kan.{u} => maps X a.val) e)

theorem shift_times {B : Kan.{u}} (e : Z = W) (l : Y = B) (x : (maps X Y.val).obj t)
    (a : (sHom Y Z).obj t) :
    (castTo X e).app t ((Times X Y Z).app t (x,a)) =
      (Times X B W).app t ((castTo X l).app t x,Right.move l e a) := by
  subst W B
  rfl

theorem right_id (x : (maps X Z.val).obj t) :
    (Times X Z Z).app t (x,unit Z t) = x :=
  congrFun (NatTrans.congr_app (MonoidalClosed.comp_id X Z.val) t) x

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

theorem row_eq {c e : Data (stages F) n} (a : c = e) {p : (link i).obj t}
    (h : atPt c.tip i = atPt e.tip i) :
    (castTo _ h).app t ((row c i).app t p) = (row e i).app t p := by subst e; rfl

theorem data_ext {c e : Data (stages F) n} (a : c.tip = e.tip)
    (h : ∀ i t (p : (link i).obj t), (castTo _ (congrArg (fun x => atPt x i) a)).app t
      ((row c i).app t p) = (row e i).app t p) : c = e := by
  have aux {x y : nerve.{u} _⦋n⦌} (l : Grid (stages F) x) (r : Grid (stages F) y)
      (a : x = y) (h : ∀ i t (p : (link i).obj t), (castTo _ (congrArg (fun x => atPt x i) a)).app t
      ((rows l i).app t p) = (rows r i).app t p) : Subsets.build l = Subsets.build r := by
    subst y
    apply congrArg Subsets.build
    apply Grid.ext
    funext i
    apply collect_inj
    apply NatTrans.ext
    funext t p
    exact h i t p
  exact (build_view c).symm.trans ((aux _ _ a h).trans (build_view e))

theorem uncast {B C : Kan.{u}} (l : B = Z) (r : C = Z) (e : B = C)
    (x : (maps X B.val).obj t) (y : (maps X C.val).obj t)
    (h : (castTo X l).app t x = (castTo X r).app t y) : (castTo X e).app t x = y := by
  subst B C
  exact h

theorem track_nat (c : Data (stages F) 0) (θ : t ⟶ r) :
    (maps (bar F) (apex c).val).map θ (track c t) = track c r := by
  rw [track,nat,single ((link (first 0)).map θ (direct t))]

abbrev Out (b d : Data (stages F) 0) := Cylinder.Mapped (X := under (diagram (stages F))) b d

@[ext] structure Display (b d : Data (stages F) 0) (n : ℕ) where
  x : ∀ i : V.{u} n, link i ⟶ sHom (apex b) (apex d)
  sq : ∀ i : V.{u} n, link i ⊗ I ⟶ maps (bar F) (apex d).val
  low : ∀ i t (p : (link i).obj t), (sq i).app t (p,clock t 0) = track d t
  high : ∀ i t (p : (link i).obj t), (sq i).app t (p,clock t 1) =
      (Times _ _ _).app t (track b t,(x i).app t p)
  join : ∀ {i j : V.{u} n} {t} (p : (link i).obj t) (c : (paths (bump i) (bump j)).obj t),
    (x j).app t (Right.join p c) = (x i).app t p
  trim : ∀ {i j : V.{u} n} {t} (p : (link i).obj t) (c : (paths (bump i) (bump j)).obj t)
    (s : I.obj t), (sq j).app t (Right.join p c,s) = (sq i).app t (p,s)

end Joined
end GLCFoundations.Spaces.Subsets
