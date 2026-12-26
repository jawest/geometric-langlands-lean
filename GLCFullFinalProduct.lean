import GLCFullFinal

/-! A final row in J × C when the C coordinate has a terminal object.
The first coordinate is an arbitrary small category. -/
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FullFinal.TerminalRow
open CoherentNerve Cocones FiniteSubcomplex DirectFinal
open CoherentNerve.Span (reverse)
open EndpointPath (I)
open FilteredField (shape)
variable {J C : Type u} [SmallCategory J] [SmallCategory C] {t : C}

abbrev row (J : Type u) [SmallCategory J] (t : C) : shape J ⟶ shape (J × C) :=
  SSet.uliftFunctor.{u+1}.map (nerveMap (CategoryTheory.Prod.sectL J t))

abbrev forget (J C : Type u) [SmallCategory J] [SmallCategory C] : shape (J × C) ⟶ shape J :=
  SSet.uliftFunctor.{u+1}.map (nerveMap (CategoryTheory.Prod.fst J C))

variable (h : IsTerminal t)

include h in
theorem ordinary (J : Type u) [SmallCategory J] [IsFiltered J] :
    (CategoryTheory.Prod.sectL J t).Full ∧ (CategoryTheory.Prod.sectL J t).Final := by
  constructor
  · exact ⟨fun a => ⟨a.1,Prod.ext rfl (h.hom_ext _ _)⟩⟩
  apply (Functor.final_iff_of_isFiltered _).mpr
  constructor
  · exact fun a => ⟨a.1,⟨(𝟙 _,h.from a.2)⟩⟩
  intro a j f g
  exact ⟨IsFiltered.coeq f.1 g.1,IsFiltered.coeqHom f.1 g.1,
    Prod.ext (IsFiltered.coeq_condition f.1 g.1) (h.hom_ext _ _)⟩

/- As in TailChart, arrows entering the terminal slice are determined
by terminality. Before crossing, the entire arrow must be retained. -/
private def atTime (t x : C) (i : Fin 2) := if i = 0 then x else t

private theorem intoEnd {x y : C} {j : Fin 2} (e : j ≠ 0)
    (f g : x ⟶ atTime t y j) (h : IsTerminal t) : f = g := by
  apply (cancel_mono (eqToHom (show atTime t y j = t from if_neg e))).mp
  exact h.hom_ext _ _

private def move {x y : C} (f : x ⟶ y) {i j : Fin 2} (p : i ≤ j) :
    atTime t x i ⟶ atTime t y j :=
  if e : j = 0 then
    eqToHom (if_pos (le_antisymm (p.trans e.le) (Fin.zero_le i))) ≫ f ≫ eqToHom (if_pos e).symm
  else h.from _ ≫ eqToHom (if_neg e).symm

private theorem still {x y : C} (f : x ⟶ y) :
    move h f (le_refl (0 : Fin 2)) = f := by
  unfold move
  rw [dif_pos rfl]
  exact (id_comp _).trans (comp_id _)

private theorem unity (x : C) (j : Fin 2) :
    move h (𝟙 x) (le_refl j) = 𝟙 _ := by
  by_cases e : j = 0
  · subst j; exact still h _
  exact intoEnd e _ _ h

private theorem compose {x y z : C} (f : x ⟶ y) (g : y ⟶ z) {i j k : Fin 2}
    (p : i ≤ j) (q : j ≤ k) :
    move h (f ≫ g) (p.trans q) = move h f p ≫ move h g q := by
  by_cases e : k = 0
  · have a := le_antisymm (q.trans e.le) (Fin.zero_le _)
    have b := le_antisymm (p.trans a.le) (Fin.zero_le _)
    subst k j i
    rw [still,still,still]
  exact intoEnd e _ _ h

private def deform {n : ℕ} (v : ComposableArrows C n)
    (b : I.{u+1} _⦋n⦌) : ComposableArrows C n where
  obj i := atTime t (v.obj i) (b.down.toOrderHom i)
  map f := move h (v.map f) (b.down.toOrderHom.monotone (leOfHom f))
  map_id _ := by rw [CategoryTheory.Functor.map_id]; exact unity h _ _
  map_comp _ _ := by rw [CategoryTheory.Functor.map_comp]; exact compose h _ _ _ _

private def run {n : ℕ} (v : ComposableArrows (J × C) n)
    (b : I.{u+1} _⦋n⦌) : ComposableArrows (J × C) n :=
  (v ⋙ CategoryTheory.Prod.fst J C).prod' (deform h (n := n) (v ⋙ CategoryTheory.Prod.snd J C) b)

def sweep (J : Type u) [SmallCategory J] :
    reverse (shape (J × C)) ⊗ I ⟶ reverse (shape (J × C)) where
  app s z := ULift.up (run h (n := s.unop.len) z.1.down (Cylinder.revTime.{u+1,u+1} z.2))
  naturality := by
    intro r s θ
    funext z
    change ULift.up (run h (n := s.unop.len) _
      (Cylinder.revTime.{u+1,u+1} (I.map θ z.2))) = _
    rw [Cylinder.revTime_map]
    rfl

def closure (J : Type u) [SmallCategory J] : Envelope.Closure (row J t) where
  r := forget J C
  back := rfl
  sweep := sweep h J
  first := by
    intro s z
    refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) ?_)
    intro i j f
    rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
    exact Prod.ext rfl (h.hom_ext _ _)
  last := by
    intro s z
    refine ULift.ext _ _ (CategoryTheory.Functor.ext (fun _ => rfl) ?_)
    intro i j f
    rw [eqToHom_refl,eqToHom_refl,id_comp,comp_id]
    exact Prod.ext rfl (still h _)
  fixed := by
    intro s z b
    let v := (row J t).app s z
    let c := v.down ⋙ CategoryTheory.Prod.snd J C
    have e : deform h (n := s.unop.len) c (Cylinder.revTime.{u+1,u+1} b) = c := by
      refine CategoryTheory.Functor.ext (fun i => ?_) ?_
      · change atTime t t _ = t
        unfold atTime
        split <;> rfl
      intro i j f
      apply (cancel_mono (eqToHom (show atTime t t
          ((Cylinder.revTime.{u+1,u+1} b).down.toOrderHom j) = t from by
        unfold atTime
        split <;> rfl))).mp
      exact h.hom_ext _ _
    exact ULift.ext _ _ (congrArg (fun w => (v.down ⋙ CategoryTheory.Prod.fst J C).prod' w) e)

include h in
theorem sections (J : Type u) [SmallCategory J] : FinalSections (row J t) :=
  fun {_ _} hp a e => Envelope.sections (closure h J) hp a e

section
variable {X Y Z : SSet.{u+1}} {i : X ⟶ Y} {j : Y ⟶ Z}

/-- Extend first in the pullback, then extend the resulting lift.
No order structure is required for this composition law. -/
theorem composeSections (a : FinalSections i) (b : FinalSections j) :
    FinalSections (i ≫ j) := by
  intro E p hp f e
  let R : (Y ⊗ E : SSet).Subcomplex := {
    obj s x := j.app s x.1 = p.app s x.2
    map := by
      intro s r φ x h
      change j.app r (Y.map φ x.1) = p.app r (E.map φ x.2)
      exact (congrFun (j.naturality φ) x.1).trans
        ((congrArg (Z.map φ) h).trans (congrFun (p.naturality φ) x.2).symm) }
  let u : (R : SSet) ⟶ Y := {
    app _ x := x.val.1
    naturality _ _ _ := rfl }
  let v : (R : SSet) ⟶ E := {
    app _ x := x.val.2
    naturality _ _ _ := rfl }
  have hu : Envelope.AfterFirst u := by
    intro n l hl w y g
    have hw : ((w.map v).map p).Matches (j.app _ y) := by
      intro k
      refine (congrFun (j.naturality (SimplexCategory.δ k.val).op) y).symm.trans ?_
      exact (congrArg (j.app _) (g k)).trans (w.face k).property
    obtain ⟨x,hx,q⟩ := hp hl _ _ hw
    exact ⟨⟨(y,x),q.symm⟩,fun k => Subtype.ext (Prod.ext (g k) (hx k)),rfl⟩
  let s : X ⟶ (R : SSet) := {
    app r x := ⟨(i.app r x,f.app r x),(congrFun (NatTrans.congr_app e r) x).symm⟩
    naturality _ _ φ := funext (fun x => Subtype.ext
      (Prod.ext (congrFun (i.naturality φ) x) (congrFun (f.naturality φ) x))) }
  obtain ⟨l,h₁,h₂⟩ := a hu s rfl
  have q : (l ≫ v) ≫ p = j := by
    apply NatTrans.ext
    funext r x
    exact (show j.app r (u.app r (l.app r x)) = _ from (l.app r x).property).symm.trans
      (congrArg (j.app r) (congrFun (NatTrans.congr_app h₂ r) x))
  obtain ⟨m,g,w⟩ := b hp _ q
  refine ⟨m,?_,w⟩
  rw [assoc,g,← assoc,h₁]
  rfl

end

include h in
theorem through {X : SSet.{u+1}} {i : X ⟶ shape J} (a : FinalSections i) :
    FinalSections (i ≫ row J t) :=
  composeSections a (sections h J)

end GLCFoundations.FullFinal.TerminalRow
