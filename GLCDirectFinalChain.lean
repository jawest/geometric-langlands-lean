import GLCDirectFinalAdjust
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 700000
noncomputable section
universe u
namespace GLCFoundations.DirectFinal
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly
open CoherentNerve.Span (reverse clock)
open EndpointPath (I hold)
open PathExtension (endpoint)
open FiniteSubcomplex.Envelope
open FilteredField
variable {K S T E : SSet.{u+1}} {A : T.Subcomplex} {B U V W : K.Subcomplex}
  {p : E ⟶ K} {t s : SimplexCategoryᵒᵖ}

/-- Keep a choice for *every* relative extension problem. At a limit these
operations glue pointwise and still solve every new problem by restriction. -/
structure State (B : K.Subcomplex) where
  dom : K.Subcomplex
  run : ∀ {E : SSet.{u+1}} {p : E ⟶ K}, Cylinder.Left p →
    ∀ {T : SSet.{u+1}} {A : T.Subcomplex} (w : Rim p B dom A), Sol w dom

instance stateOrder : Preorder (State B) where
  le a b := ∃ l : a.dom ≤ b.dom, ∀ {E : SSet.{u+1}} {p : E ⟶ K} (hp : Cylinder.Left p)
    {T : SSet.{u+1}} {A : T.Subcomplex} (w : Rim p B b.dom A) t x (h : x ∈ a.dom.obj t) y,
    (b.run hp w).val x (l t h) y = (a.run hp (w.trim l)).val x h y
  le_refl _ := ⟨le_rfl, fun {_ _} _ {_ _} _ _ _ _ _ => rfl⟩
  le_trans _ _ _ := by
    rintro ⟨l,b⟩ ⟨m,c⟩
    exact ⟨l.trans m,fun {_ _} hp {_ _} w _ _ _ _ =>
      (c hp w _ _ _ _).trans (b hp (w.trim m) _ _ _ _)⟩

theorem dom_le {a b : State B} (e : a ≤ b) : a.dom ≤ b.dom := e.choose

theorem join (C : Set (State B)) (ch : IsChain (· ≤ ·) C) :
    ∃ a : State B, (∀ v ∈ C, v ≤ a) ∧ a.dom = ⨆ v : C, v.val.dom := by
  let D : K.Subcomplex := {
    obj t x := ∃ v ∈ C, x ∈ v.dom.obj t
    map φ _ h := by obtain ⟨v,l,r⟩ := h;exact ⟨v,l,v.dom.map φ r⟩ }
  have sub (v : State B) (l : v ∈ C) : v.dom ≤ D := fun _ _ h => ⟨v,l,h⟩
  have run {E : SSet.{u+1}} {p : E ⟶ K} (hp : Cylinder.Left p) {T : SSet.{u+1}}
      {A : T.Subcomplex} (w : Rim p B D A) :
      ∃ a : Sol w D, ∀ v (l : v ∈ C) t x (b : x ∈ v.dom.obj t) y,
        a.val x (sub v l _ b) y = (v.run hp (w.trim (sub v l))).val x b y := by
    let f {t} x (h : x ∈ D.obj t) :=
      (h.choose.run hp (w.trim (sub _ h.choose_spec.1))).val x h.choose_spec.2
    have pick {t} x (h : x ∈ D.obj t) (v : State B) (a : v ∈ C) (b : x ∈ v.dom.obj t) y :
        f x h y = (v.run hp (w.trim (sub v a))).val x b y := by
      have agree (u : State B) (g : u ∈ C) (m : x ∈ u.dom.obj t) :
          (u.run hp (w.trim (sub u g))).val x m y = (v.run hp (w.trim (sub v a))).val x b y := by
        by_cases q : u = v
        · subst u; rfl
        rcases ch g a q with ⟨_,r⟩ | ⟨_,r⟩
        · exact (r hp (w.trim (sub v a)) _ _ m _).symm
        exact r hp (w.trim (sub u g)) _ _ b _
      exact agree _ h.choose_spec.1 _
    refine ⟨⟨le_rfl,@f,?_,fun _ h _ =>
      (h.choose.run hp (w.trim (sub _ h.choose_spec.1))).lies _ _ _,
      fun _ h _ _ => (h.choose.run hp (w.trim (sub _ h.choose_spec.1))).fixed _ _ _ _⟩,
      fun v l _ _ b _ => pick _ _ v l b _⟩
    intro t s φ x h y
    exact (pick _ _ _ h.choose_spec.1 (h.choose.dom.map φ h.choose_spec.2) _).trans
      ((h.choose.run hp (w.trim (sub _ h.choose_spec.1))).nat _ _ _ _)
  refine ⟨⟨D,fun {_ _} hp {_ _} w => (run hp w).choose⟩,fun v a =>
    ⟨sub v a,fun {_ _} hp {_ _} w => (run hp w).choose_spec v a⟩,?_⟩
  apply le_antisymm
  · rintro t x ⟨v,a,h⟩
    exact (le_iSup (fun i : C => i.val.dom) ⟨v,a⟩) t h
  exact iSup_le fun i _ _ h => ⟨i.val,i.property,h⟩

/-- Stability under a nonempty chain of regions without a countability bound. -/
theorem chain (B : K.Subcomplex) (D : Set K.Subcomplex) (inh : D.Nonempty)
    (ch : IsChain (· ≤ ·) D) (g : ∀ W ∈ D, Good B W) : Good B (sSup D) := by
  let F : Set (State B) := {v | v.dom ≤ sSup D ∧ ∀ W ∈ D, W ≤ v.dom ∨ v.dom ≤ W}
  have closed : ∀ C ⊆ F, IsChain (· ≤ ·) C → ∀ x ∈ C, ∃ v ∈ F, ∀ u ∈ C, u ≤ v := by
    intro C h l _ _
    obtain ⟨v,a,b⟩ := join C l
    refine ⟨v,⟨?_,?_⟩,a⟩
    · rw [b];exact iSup_le fun i => (h i.property).1
    intro W r
    by_cases m : W ≤ v.dom
    · exact .inl m
    right
    rw [b]
    exact iSup_le fun i => ((h i.property).2 W r).resolve_left fun u =>
      m (u.trans (dom_le (a _ i.property)))
  obtain ⟨W,r⟩ := inh
  let s : State B := ⟨W,fun {_ _} hp {_ _} w => (g W r hp w).some⟩
  have h : s ∈ F := by
    refine ⟨le_sSup r,?_⟩
    intro V e
    by_cases l : V = W
    · exact .inl l.le
    exact ch e r l
  obtain ⟨a,_,z⟩ := zorn_le_nonempty₀ F closed _ h
  have full : sSup D = a.dom := by
    refine le_antisymm (sSup_le ?_) z.1.1
    intro V m
    rcases z.1.2 V m with l | l
    · exact l
    have ga : Good B a.dom := fun {_ _} hp {_ _} w => ⟨a.run hp w⟩
    have more {E : SSet.{u+1}} {p : E ⟶ K} (hp : Cylinder.Left p)
        {T : SSet.{u+1}} {A : T.Subcomplex} (w : Rim p B V A) :=
      adjust hp ga l (g V m hp w).some (show Sol w a.dom from
        let u := a.run hp (w.trim l)
        ⟨l,u.val,u.nat,u.lies,u.fixed⟩)
    let v : State B := ⟨V,fun {_ _} hp {_ _} w => (more hp w).choose⟩
    have hv : v ∈ F := by
      refine ⟨le_sSup m,?_⟩
      intro Y j
      by_cases e : Y = V
      · exact .inl e.le
      exact ch j m e
    exact dom_le (z.2 hv ⟨l,fun {_ _} hp {_ _} w => (more hp w).choose_spec⟩)
  rw [full]
  exact fun {_ _} hp {_ _} w => ⟨a.run hp w⟩

end GLCFoundations.DirectFinal
