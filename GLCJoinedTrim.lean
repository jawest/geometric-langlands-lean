import GLCRightExactTest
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

/-- A union with exact intersections. No natural retractions
or compatible choices of paths at the stages are required. -/
structure Cover (J : Type u) where
  D : Finset J ⥤ Kan.{u}
  c : Cocone D
  inject : ∀ s t, Function.Injective (((c.ι.app s) : (D.obj s).val ⟶ c.pt.val).app t)
  total : ∀ t (x : c.pt.val.obj t), ∃ s, x ∈ Set.range ((c.ι.app s).app t)
  meet : ∀ s b t (x : c.pt.val.obj t),
    x ∈ Set.range ((c.ι.app s).app t) → x ∈ Set.range ((c.ι.app b).app t) →
    x ∈ Set.range ((c.ι.app (s ⊓ b)).app t)
  base : ∀ t, c.pt.val.obj t → (D.obj ⊥).val.obj t

variable {J : Type u} (F : Cover J) {t r : SimplexCategoryᵒᵖ}
abbrev stages := F.D
abbrev into := F.c
abbrev union := F.c.pt
abbrev small := F.c.pt.val
abbrev atStage (s) := (F.D.obj s).val
abbrev enter (s) : atStage F s ⟶ small F := F.c.ι.app s
abbrev up {s b : Finset J} (l : s ≤ b) : atStage F s ⟶ atStage F b := F.D.map (homOfLE l)
theorem step {s b : Finset J} (f : s ⟶ b) :
    up F (leOfHom f) ≫ enter F b = enter F s := F.c.w f

variable {F}
def In (x : (small F).obj t) (s : Finset J) := x ∈ Set.range ((enter F s).app t)
theorem here (s) (x : (atStage F s).obj t) : In ((enter F s).app t x) s := ⟨x,rfl⟩
theorem In.map {s} {x : (small F).obj t} (h : In x s) (f : t ⟶ r) :
    In ((small F).map f x) s := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨_,congrFun ((enter F s).naturality f) y⟩
theorem In.mono {s b} {x : (small F).obj t} (h : In x s) (l : s ≤ b) : In x b := by
  obtain ⟨y,rfl⟩ := h
  exact ⟨_,congrFun (NatTrans.congr_app (step F (homOfLE l)) t) y⟩

/-- Temporary fallback outside the chart is only a function of sets.
Naturality is used and proved exclusively on the chart. -/
def mask (F : Cover J) (s : Finset J) (x : (small F).obj t) :=
  if In x s then x else (enter F ⊥).app t (F.base t x)
theorem In.cap {s} {x : (small F).obj t} (h : In x s) (b) :
    In (mask F b x) (s ⊓ b) := by
  unfold mask
  split
  next e => exact F.meet s b t x h e
  exact (here _ _).mono bot_le
theorem inside (F : Cover J) (s) (x : (small F).obj t) : In (mask F s x) s := by
  unfold mask
  split
  next h => exact h
  exact (here _ _).mono bot_le
theorem masks (F : Cover J) (s b) (x : (small F).obj t) :
    mask F b (mask F s x) = mask F (s ⊓ b) x := by
  have h : In x (s ⊓ b) ↔ In x s ∧ In x b :=
    ⟨fun e => ⟨e.mono inf_le_left,e.mono inf_le_right⟩,fun e => F.meet _ _ _ _ e.1 e.2⟩
  have a : In ((enter F ⊥).app t (F.base t x)) b := (here _ _).mono bot_le
  by_cases r : In x s <;> simp only [mask,h,r,a,true_and,false_and,if_false,if_true]
theorem owns {s} {x : (small F).obj t} : mask F s x = x ↔ In x s :=
  ⟨fun e => e ▸ inside F s x,fun h => if_pos h⟩
theorem respect {s} {x : (small F).obj t} (h : In x s) (f : t ⟶ r) :
    mask F s ((small F).map f x) = (small F).map f (mask F s x) := by
  rw [owns.mpr h,owns.mpr (h.map f)]

def back (F : Cover J) (s) (x : (small F).obj t) := (inside F s x).choose
theorem In.expand {s} {x : (small F).obj t} (h : In x s) :
    (enter F s).app t (back F s x) = x :=
  (inside F s x).choose_spec.trans (owns.mpr h)
theorem In.raise {s b} {x : (small F).obj t} (h : In x s) (l : s ≤ b) :
    (up F l).app t (back F s x) = back F b x := by
  apply F.inject b t
  exact (congrFun (NatTrans.congr_app (step F (homOfLE l)) t) _).trans
    (h.expand.trans (h.mono l).expand.symm)
theorem In.back_map {s} {x : (small F).obj t} (h : In x s) (f : t ⟶ r) :
    back F s ((small F).map f x) = (atStage F s).map f (back F s x) := by
  apply F.inject s r
  exact (h.map f).expand.trans (((congrFun ((enter F s).naturality f) (back F s x)).trans
    (congrArg ((small F).map f) h.expand)).symm)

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


structure Token (t : SimplexCategoryᵒᵖ) where
  p : ℕ
  d : Word J p
  i : V.{u} p
  u : (Right.leg i).obj t
  x : (small F).obj t
  h : In x (d.obj i.down)

variable {F}

theorem climb (d : Word J p) (a : (paths i' i).obj t) : d.obj i'.down ≤ d.obj i.down :=
  leOfHom (d.map (homOfLE (show i'.down ≤ i.down from
    SimplicialThickening.Path.le (J := V p) (i := i') (j := i) (a.obj 0))))

inductive Rel : Token F t → Token F t → Prop
  | change {p q : ℕ} (d : Word J p) (f : ⦋q⦌ ⟶ ⦋p⦌) (j : V.{u} q) (u : (Right.leg j).obj t)
      (x : (small F).obj t) (h : In x (d.obj (act f j).down)) :
    Rel ⟨q,res d f,j,u,x,h⟩ ⟨p,d,act f j,send f u,x,h⟩
  | pre {p : ℕ} (d : Word J p) {i' i : V.{u} p} (a : (paths i' i).obj t) (u : (Right.leg i).obj t)
      (x : (small F).obj t) (h : In x (d.obj i'.down)) :
    Rel ⟨p,d,i',Right.join (before a) u,x,h⟩ ⟨p,d,i,u,x,h.mono (climb d a)⟩

theorem tok_eq {d e : Word J p} {u v : (Right.leg i).obj t} {x y : (small F).obj t}
    {h : In x (d.obj i.down)} {k : In y (e.obj i.down)} (a : d = e) (b : u = v) (c : x = y) :
    (⟨p,d,i,u,x,h⟩ : Token F t) = ⟨p,e,i,v,y,k⟩ := by subst e v y; rfl

theorem send_nat (f : ⦋q⦌ ⟶ ⦋p⦌) (u : (Right.leg j).obj t) (θ : t ⟶ r) :
    (Right.leg _).map θ (send f u) = send f ((Right.leg j).map θ u) :=
  (congrFun ((Right.push (act (Right.extend f)) (act_old f j) (act_end f)).naturality θ) u).symm

def Token.pull (f : t ⟶ r) (z : Token F t) : Token F r :=
  ⟨_,z.d,z.i,(Right.leg z.i).map f z.u,(small F).map f z.x,z.h.map f⟩

theorem Rel.pull (f : t ⟶ r) {z b : Token F t} (h : Rel z b) : Rel (z.pull f) (b.pull f) := by
  cases h with
  | change d g j u x h =>
    simp only [Token.pull,send_nat]
    exact .change d g j ((Right.leg j).map f u) _ (h.map f)
  | pre d a u x h =>
    exact .pre d ((paths _ _).map f a) ((Right.leg _).map f u) _ (h.map f)

def bar (F : Cover J) : SSet.{u} where
  obj t := Quot (Rel (F := F) (t := t))
  map f := Quot.map (Token.pull f) (fun _ _ h => h.pull f)
  map_id t := by
    funext x
    induction x using Quot.ind with | _ z =>
    apply congrArg (Quot.mk Rel)
    obtain ⟨p,d,i,u,x,h⟩ := z
    exact tok_eq rfl (FunctorToTypes.map_id_apply _ u) (FunctorToTypes.map_id_apply _ x)
  map_comp f g := by
    funext x
    induction x using Quot.ind with | _ z =>
    apply congrArg (Quot.mk Rel)
    exact tok_eq rfl (FunctorToTypes.map_comp_apply _ f g z.u) (FunctorToTypes.map_comp_apply _ f g z.x)

abbrev gen (z : Token F t) : (bar F).obj t := Quot.mk Rel z

theorem gen_surj (z : (bar F).obj t) : ∃ w : Token F t, gen w = z := by
  induction z using Quot.ind
  exact ⟨_,rfl⟩

def project (F : Cover J) : bar F ⟶ small F where
  app _ := Quot.lift Token.x (by intro z w h;cases h <;> rfl)
  naturality _ _ _ := by funext x;induction x using Quot.ind;rfl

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


variable {F}
theorem change_of {d : Word J p} {e : Word J q} (f : ⦋q⦌ ⟶ ⦋p⦌) (h : e = res d f)
    (w : act f j = i) {u : (Right.leg j).obj t} {v : (Right.leg i).obj t}
    (l : ∀ r x, old x ∈ (v.obj r).I ↔ ∃ z, old z ∈ (u.obj r).I ∧ act f z = x)
    {x : (small F).obj t} {a : In x (e.obj j.down)} {b : In x (d.obj i.down)} :
    gen ⟨q,e,j,u,x,a⟩ = gen ⟨p,d,i,v,x,b⟩ := by
  subst e i
  have r : v = send f u := by
    apply Prism.has_ext (m := t.unop.len)
    intro k z
    exact (l k.down z).trans (send_old f u k.down z).symm
  subst v
  exact Quot.sound (Rel.change d f j u x a)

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


variable {F}
def clip (s : Finset J) (z : Token F t) : Token F t :=
  ⟨_,trim s z.d,z.i,z.u,mask F s z.x,z.h.cap s⟩

def add (s : Finset J) (z : Token F t) (a : I.obj t) : Token F t :=
  ⟨_,cap s z.d,old z.i,gate z.u a,mask F s z.x,by rw [cap_old];exact z.h.cap s⟩

theorem clip_rel (s : Finset J) {z w : Token F t} (e : Rel z w) : Rel (clip s z) (clip s w) := by
  cases e with
  | change d g j u x h => exact .change (trim s d) g j u _ (h.cap s)
  | pre d a u x h => exact .pre (trim s d) a u _ (h.cap s)

theorem add_rel (s : Finset J) (a : I.obj t) {z w : Token F t} (e : Rel z w) :
    gen (add s z a) = gen (add s w a) := by
  cases e with
  | change d g j u x h => exact change_of (Right.extend g) (cap_res s d g) (act_old g j) (gate_send g u a)
  | @pre p d i' i b u x h =>
    simp only [add,gate_pre]
    exact Quot.sound (Rel.pre (cap s d) (i' := old i') (i := old i) (before b) (gate u a) _ (by rw [cap_old];exact h.cap s))

variable (F)
def projectTo (s : Finset J) : (bar F).obj t → (bar F).obj t :=
  Quot.map (clip s) (fun _ _ h => clip_rel s h)
def append (s : Finset J) (b : (bar F ⊗ I).obj t) : (bar F).obj t :=
  Quot.lift (fun z => gen (add s z b.2)) (fun _ _ e => add_rel s b.2 e) b.1

theorem clip_map (s : Finset J) (x : (bar F).obj t) (f : t ⟶ r)
    (h : In ((project F).app t x) s) :
    projectTo F s ((bar F).map f x) = (bar F).map f (projectTo F s x) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg gen (show clip s (z.pull f) = (clip s z).pull f from
    tok_eq rfl rfl (respect h f))

theorem append_map (s : Finset J) (x : (bar F).obj t) (a : I.obj t) (f : t ⟶ r)
    (h : In ((project F).app t x) s) :
    append F s ((bar F).map f x,I.map f a) = (bar F).map f (append F s (x,a)) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg gen (show add s (z.pull f) (I.map f a) = (add s z a).pull f from
    tok_eq rfl rfl (respect h f))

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


variable {F}
abbrev vertexAt (s : Finset J) (x : (small F).obj t) (h : In x s) : (bar F).obj t :=
  gen ⟨0,ComposableArrows.mk₀ s,first 0,seed t,x,h⟩

theorem time_one (s : Finset J) (z : Token F t) :
    gen (add s z (clock t 1)) = vertexAt s (mask F s z.x)
      (inside _ _ _) := by
  simp only [add,gate_one]
  let d := cap s z.d
  have a : In (mask F s z.x) (d.obj (old z.i).down) := by
    unfold d;rw [cap_old];exact z.h.cap s
  refine (Quot.sound (Rel.pre d (i' := old z.i) (i := endPt z.p) z.u (startAt _ t) _ a)).trans ?_
  have l : ComposableArrows.mk₀ s = res d (focus (endPt.{u} z.p)) :=
    ComposableArrows.ext₀ (cap_end s z.d).symm
  exact (change_of (focus (endPt.{u} z.p)) l (j := first 0) (i := endPt _) rfl
    (v := startAt _ t) (u := seed t) (send_old _ _)).symm

theorem time_zero (s : Finset J) (z : Token F t) :
    gen (add s z (clock t 0)) = gen (clip s z) := by
  simp only [add,gate_zero,clip]
  exact (change_of (Right.initial z.p) (cap_front s z.d).symm (j := z.i) (i := old z.i)
    rfl (send_old _ _)).symm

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


variable {F}
def AtTop (x y : (bar F ⊗ I).obj t) :=
  x.2 = clock t 1 ∧ y.2 = clock t 1 ∧
    (project F).app t x.1 = (project F).app t y.1

def tube (F : Cover J) : SSet.{u} where
  obj t := Quot (AtTop (F := F) (t := t))
  map f := Quot.map ((bar F ⊗ I).map f) (by
    intro x y h
    exact ⟨congrArg (I.map f) h.1,congrArg (I.map f) h.2.1,
      (congrFun ((project F).naturality f) x.1).trans
        ((congrArg ((small F).map f) h.2.2).trans
          (congrFun ((project F).naturality f) y.1).symm)⟩)
  map_id t := by
    funext x
    induction x using Quot.ind with | _ z =>
    exact congrArg (Quot.mk AtTop) (FunctorToTypes.map_id_apply (bar F ⊗ I) z)
  map_comp f g := by
    funext x
    induction x using Quot.ind with | _ z =>
    exact congrArg (Quot.mk AtTop) (FunctorToTypes.map_comp_apply (bar F ⊗ I) f g z)

abbrev mark (x : (bar F).obj t) (a : I.obj t) : (tube F).obj t :=
  Quot.mk AtTop (x,a)

theorem mark_surj (z : (tube F).obj t) : ∃ x a, mark x a = z := by
  induction z using Quot.ind with | _ z => exact ⟨z.1,z.2,rfl⟩

theorem top_eq {x y : (bar F).obj t} (e : (project F).app t x = (project F).app t y) :
    mark x (clock t 1) = mark y (clock t 1) := Quot.sound (show AtTop _ _ from ⟨rfl,rfl,e⟩)

def time (F : Cover J) : tube F ⟶ I where
  app _ := Quot.lift Prod.snd (fun _ _ h => h.1.trans h.2.1.symm)
  naturality _ _ _ := by funext z;induction z using Quot.ind;rfl

def bottom (F : Cover J) : (tube F).Subcomplex where
  obj t z := (time F).app t z = clock t 0
  map f z h := (congrFun ((time F).naturality f) z).trans (congrArg (I.map f) h)

def base (F : Cover J) : bar F ⟶ (bottom F : SSet) where
  app t x := ⟨mark x (clock t 0),rfl⟩
  naturality _ _ _ := by funext x;exact Subtype.ext rfl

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


variable {F}

theorem twice (s b : Finset J) (x : (bar F).obj t) :
    projectTo F b (projectTo F s x) = projectTo F (s ⊓ b) x := by
  obtain ⟨z,rfl⟩ := gen_surj x
  have e : trim b (trim s z.d) = trim (s ⊓ b) z.d :=
    ComposableArrows.ext (fun i => inf_assoc _ _ _) (fun _ _ => Subsingleton.elim _ _)
  exact congrArg gen (show clip b (clip s z) = clip (s ⊓ b) z from tok_eq e rfl (masks _ _ _ _))

theorem supported (x : (bar F).obj t) : ∃ s, projectTo F s x = x := by
  obtain ⟨z,rfl⟩ := gen_surj x
  let s := z.d.obj (Fin.last z.p)
  have h (i) : z.d.obj i ≤ s := leOfHom (z.d.map (homOfLE (Fin.le_last i)))
  have e : trim s z.d = z.d :=
    ComposableArrows.ext (fun i => inf_eq_left.mpr (h i)) (fun _ _ => Subsingleton.elim _ _)
  exact ⟨s,congrArg gen (show clip s z = z from tok_eq e rfl (owns.mpr (z.h.mono (h _))))⟩

theorem add_fixed (s : Finset J) (x : (bar F).obj t) (a : I.obj t) :
    projectTo F s (append F s (x,a)) = append F s (x,a) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg gen (show clip s (add s z a) = add s z a from
    tok_eq (cap_trim s z.d) rfl (by rw [add];dsimp only; rw [masks,inf_idem]))

end Joined
end GLCFoundations.Spaces.Subsets
