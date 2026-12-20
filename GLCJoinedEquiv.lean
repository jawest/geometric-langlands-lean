import GLCJoinedTrim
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


open Transport (meet meet_zero meet_one meet_swap)
variable {F}
theorem forget (s : Finset J) (x : (bar F).obj t) (a : I.obj t) :
    (project F).app t (append F s (x,a)) =
    mask F s ((project F).app t x) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  rfl

theorem forget_one (s : Finset J) {x y : (bar F).obj t}
    (e : (project F).app t x = (project F).app t y) :
    append F s (x,clock t 1) = append F s (y,clock t 1) := by
  obtain ⟨z,rfl⟩ := gen_surj x
  obtain ⟨w,rfl⟩ := gen_surj y
  refine (time_one s z).trans (Eq.trans ?_ (time_one s w).symm)
  exact congrArg gen (tok_eq rfl rfl (congrArg (mask F s) e))

def slide (F : Cover J) (s : Finset J) (z : (tube F ⊗ I).obj t) : (tube F).obj t := Quot.lift (fun x : (bar F ⊗ I).obj t =>
    mark (append F s x) (meet x.2 z.2)) (by
      rintro ⟨x,a⟩ ⟨y,b⟩ ⟨ha,hb,e⟩
      dsimp only at ha hb ⊢
      subst a b
      rw [forget_one s e]) z.1
def turn (F : Cover J) (s : Finset J) (z : (tube F ⊗ I).obj t) : (tube F).obj t := Quot.lift (fun x : (bar F ⊗ I).obj t =>
    mark (append F s (x.1,meet x.2 z.2)) x.2) (by
      rintro ⟨x,a⟩ ⟨y,b⟩ ⟨ha,hb,e⟩
      dsimp only at ha hb ⊢
      subst a b
      apply top_eq
      rw [forget,forget,e]) z.1
def shrink (F : Cover J) (s : Finset J) (x : (tube F).obj t) := turn F s (x,clock t 0)

theorem trim_mark (s : Finset J) (x : (bar F).obj t) (a : I.obj t) :
    shrink F s (mark x a) = mark (projectTo F s x) a := by
  change mark (append F s (x,meet a (clock t 0))) _ = _
  rw [meet_zero]
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg (fun w => mark w a) (time_zero s z)

def underlyingAt (t) : (tube F).obj t → (small F).obj t :=
  Quot.lift (fun z => (project F).app t z.1) (fun _ _ h => h.2.2)

theorem valid (s) (x : (bar F).obj t) (a : I.obj t)
    (h : shrink F s (mark x a) = mark x a) : In ((project F).app t x) s := by
  rw [trim_mark] at h
  apply owns.mp
  obtain ⟨z,rfl⟩ := gen_surj x
  exact congrArg (underlyingAt (F := F) t) h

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


open Transport (meet meet_zero meet_one meet_swap)
def piece (s : Finset J) : (tube F).Subcomplex where
  obj t x := shrink F s x = x
  map f z h := by
    obtain ⟨x,a,rfl⟩ := mark_surj z
    have g := clip_map F s x f (valid s x a h)
    change shrink F s (mark x a) = mark x a at h
    rw [trim_mark] at h
    change shrink F s (mark ((bar F).map f x) (I.map f a)) = _
    rw [trim_mark,g]
    exact congrArg ((tube F).map f) h

def H (s : Finset J) : Coverage.Move (piece F s) where
  app t z := ⟨slide F s (z.1.val,z.2),by
    generalize z.1.val = x
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change shrink F s (mark (append F s (x,a)) (meet a z.2)) = _
    rw [trim_mark,add_fixed];rfl⟩
  naturality := by
    intro t r f
    funext ⟨⟨z,h⟩,b⟩
    obtain ⟨x,a,rfl⟩ := mark_surj z
    exact Subtype.ext (congrArg (fun w => mark w (I.map f (meet a b)))
      (append_map F s x a f (valid s x a h)))

def G (s : Finset J) : Coverage.Move (piece F s) where
  app t z := ⟨turn F s (z.1.val,z.2),by
    generalize z.1.val = x
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change shrink F s (mark (append F s (x,meet a z.2)) a) = _
    rw [trim_mark,add_fixed];rfl⟩
  naturality := by
    intro t r f
    funext ⟨⟨z,h⟩,b⟩
    obtain ⟨x,a,rfl⟩ := mark_surj z
    exact Subtype.ext (congrArg (fun w => mark w (I.map f a))
      (append_map F s x (meet a b) f (valid s x a h)))

theorem local_ext (s : Finset J) : Coverage.Extends (bottom F) (piece F s) := by
  apply Coverage.retracts (H F s) (G F s)
  · intro t x h i
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change a = clock t 0 at h
    change meet a i = _
    rw [h,meet_swap,meet_zero]
  · intro t x h i
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    exact h
  · intro t x
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    exact meet_zero a
  · ext t x : 2
    apply Subtype.ext
    rcases x with ⟨x,hx⟩
    obtain ⟨x,a,rfl⟩ := mark_surj x
    change mark (append F s (x,a)) (meet a (clock t 1)) =
      mark (append F s (x,meet a (clock t 1))) a
    rw [meet_one]
  ext t x : 2
  exact Subtype.ext x.property

theorem global_ext : Coverage.Extends (bottom F) ⊤ := by
  have e (s b : Finset J) {t} (x : (tube F).obj t) :
      shrink F b (shrink F s x) = shrink F (s ⊓ b) x := by
    obtain ⟨x,a,rfl⟩ := mark_surj x
    rw [trim_mark,trim_mark,trim_mark,twice]
  apply Coverage.cover (piece F) _ _ (local_ext F)
  · intro t x
    obtain ⟨x,a,rfl⟩ := mark_surj x
    obtain ⟨s,h⟩ := supported x
    exact ⟨s,(trim_mark s x a).trans (congrArg (fun w => mark w a) h)⟩
  · intro i j l t x h
    have a := e i j x
    change shrink F i x = x at h
    rw [h,inf_eq_left.mpr l] at a
    exact a.trans h
  intro i j t x h
  exact (e i j x).symm.trans ((congrArg (shrink F j) h.1).trans h.2)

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
theorem project_onto (x : (small F).obj t) : ∃ z, (project F).app t z = x := by
  obtain ⟨s,y,h⟩ := F.total t x
  exact ⟨vertexAt s _ (here s y),h⟩

def sectionAt (x : (small F).obj t) := (project_onto x).choose

def top (F : Cover J) : small F ⟶ tube F where
  app t x := mark (sectionAt x) (clock t 1)
  naturality := by
    intro t r f
    funext x
    apply top_eq
    exact (project_onto _).choose_spec.trans (((congrFun ((project F).naturality f) (sectionAt x)).trans
      (congrArg ((small F).map f) (project_onto x).choose_spec)).symm)

theorem top_project (x : (bar F).obj t) :
    (top F).app t ((project F).app t x) = mark x (clock t 1) :=
  top_eq (project_onto _).choose_spec

def point (F : Cover J) : tube F ⟶ small F where
  app t := Quot.lift (fun z => (project F).app t z.1) (fun _ _ h => h.2.2)
  naturality := by
    intro t r f
    funext x
    obtain ⟨y,a,rfl⟩ := mark_surj x
    exact congrFun ((project F).naturality f) y

def rep (x : (tube F).obj t) := (mark_surj x).choose

theorem rep_spec (x : (tube F).obj t) :
    (project F).app t (rep x) = (point F).app t x := by
  obtain ⟨a,h⟩ := (mark_surj x).choose_spec
  exact congrArg ((point F).app t) h

theorem inj : Function.Injective (fun x : (bar F).obj t => mark x (clock t 0)) := by
  let l : (tube F).obj t → Option ((bar F).obj t) :=
    Quot.lift (fun z => if z.2 = clock t 1 then none else some z.1)
      (by intro x y e; dsimp only; rw [if_pos e.1,if_pos e.2.1])
  have n : Span.clock.{u} t 0 ≠ clock t 1 := by
    intro e
    have : (0 : Fin 2) = 1 := congrArg (fun z : I.obj t => z.down.toOrderHom 0) e
    contradiction
  have h (x : (bar F).obj t) : l (mark x (clock t 0)) = some x := if_neg n
  intro x y e
  exact Option.some.inj ((h x).symm.trans ((congrArg l e).trans (h y)))

theorem rep_base (x : (bar F).obj t) : rep (mark x (clock t 0)) = x := by
  obtain ⟨a,h⟩ := (mark_surj (mark x (clock t 0))).choose_spec
  have e : a = clock t 0 := congrArg ((time F).app t) h
  subst a
  exact inj h

variable {P X Y : SSet.{u}}

theorem ev_rest (g : P ⟶ X) (x : P.obj t) (y : (maps X Y).obj t) :
    (Spaces.eval P Y).app t (x,(Spaces.restrict g Y).app t y) =
    (Spaces.eval X Y).app t (g.app t x,y) := by
  have h := Straight.read_restrict (𝟙 (maps X Y)) g
  rw [Category.id_comp,Straight.read,Straight.read,MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_eq] at h
  exact congrFun (NatTrans.congr_app h t) (y,x)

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


variable (Y : SSet.{u})
abbrev index := Spaces.restrict (project F) Y
def fixed : (maps (bar F) Y).Subcomplex where
  obj t := Set.range ((index F Y).app t)
  map f := by
    rintro _ ⟨v,rfl⟩
    exact ⟨_,congrFun ((index F Y).naturality f) v⟩

def boundary : Coverage.Wall (bottom F) ⊤ (fixed F Y) Y where
  val {t} z _ p _ := (Spaces.eval _ Y).app t (rep z,p)
  nat := by
    intro t r f z h p e
    refine Eq.trans ?_ (congrFun ((Spaces.eval (bar F) Y).naturality f) (rep z,p))
    rcases e with hz|⟨v,rfl⟩
    · obtain ⟨x,a,rfl⟩ := mark_surj z
      change a = clock t 0 at hz
      subst a
      change (Spaces.eval _ Y).app r (rep (mark ((bar F).map f x) (clock r 0)),(maps (bar F) Y).map f p) =
        (Spaces.eval _ Y).app r ((bar F).map f (rep (mark x (clock t 0))),(maps (bar F) Y).map f p)
      rw [rep_base,rep_base]
    change (Spaces.eval _ Y).app r (_, (maps (bar F) Y).map f ((index F Y).app t v)) =
      (Spaces.eval _ Y).app r ((bar F).map f (rep z),
        (maps (bar F) Y).map f ((index F Y).app t v))
    have a := congrFun ((index F Y).naturality f) v
    have b := congrFun ((project F).naturality f) (rep z)
    simp only [types_comp_apply] at a b
    rw [← a,index,ev_rest,ev_rest,rep_spec,b,rep_spec]
    exact congrArg (fun a => (Spaces.eval _ Y).app r (a,(maps (small F) Y).map f v)) (congrFun ((point F).naturality f) z)

theorem extend [SSet.KanComplex Y] :
    ∃ v : tube F ⊗ maps (bar F) Y ⟶ Y,
      (∀ {t} x p, v.app t (mark x (clock t 0),p) = (Spaces.eval _ Y).app t (x,p)) ∧
      (∀ {t} x p, v.app t ((top F).app t x,(index F Y).app t p) =
        (Spaces.eval _ Y).app t (x,p)) := by
  obtain ⟨v,h⟩ := global_ext F (boundary F Y)
  let u : tube F ⟶ ((⊤ : (tube F).Subcomplex) : SSet) :=
    {app := fun _ x => ⟨x,trivial⟩, naturality := fun _ _ _ => rfl}
  refine ⟨u ▷ _ ≫ v,?_,?_⟩
  · intro t x p
    refine (h (mark x (clock t 0)) trivial p (Or.inl rfl)).trans ?_
    exact congrArg (fun w => (Spaces.eval _ Y).app t (w,p)) (rep_base x)
  intro t x p
  refine (h ((top F).app t x) trivial _ (Or.inr ⟨p,rfl⟩)).trans ?_
  change (Spaces.eval _ Y).app t (rep _,(Spaces.restrict (project F) Y).app t p) = _
  rw [ev_rest,rep_spec]
  exact congrArg (fun a => (Spaces.eval _ Y).app t (a,p)) (project_onto x).choose_spec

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


open MonoidalClosed
variable (Y : SSet.{u})
def prism : bar F ⊗ (maps (bar F) Y ⊗ I) ⟶ tube F ⊗ maps (bar F) Y where
  app _ z := (mark z.1 z.2.2,z.2.1)
  naturality _ _ _ := rfl

/-- Restricting along the resolution is a simplicial homotopy equivalence. -/
theorem equiv [SSet.KanComplex Y] : Straight.EquivMap (index F Y) := by
  obtain ⟨v,h,l⟩ := extend F Y
  let g := curry (top F ▷ _ ≫ v)
  have a : index F Y ≫ g = 𝟙 _ := by
    apply uncurry_injective
    unfold g
    rw [uncurry_natural_left,uncurry_curry,uncurry_eq]
    ext t ⟨x,y⟩ : 2
    exact l x y
  refine ⟨g,?_,curry (prism F Y ≫ v),?_,?_⟩
  · rw [a]
    exact ⟨{app := fun _ z => z.1,naturality := fun _ _ _ => rfl},rfl,rfl⟩
  · apply uncurry_injective
    rw [uncurry_natural_left,uncurry_curry,uncurry_eq]
    ext t ⟨x,y⟩ : 2
    exact h x y
  apply uncurry_injective
  unfold g
  rw [uncurry_natural_left,uncurry_curry,index,Spaces.restrict,uncurry_pre_app,uncurry_curry]
  ext t ⟨x,y⟩ : 2
  exact congrArg (fun z => v.app t (z,y)) (top_project x).symm

end Joined
end GLCFoundations.Spaces.Subsets
