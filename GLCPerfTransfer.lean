import GLCPerfJoined

/-! # Restriction and transfer of coherent square universal properties -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.PerfectNerve
open CoherentNerve CoherentNerve.Span CoherentNerve.Span.Under
open CoherentNerve.Right (arr)
variable {n m : ℕ} {X Y Z : SSet.{u}} {p : X ⟶ Y}

open Square
namespace Emb
variable (h : Emb p) (Q : Diagram X)

include h in
theorem push (q : Square.IsPushout (Q ≫ p)) : Square.IsPushout Q := by
  let f := X.δ 2 (lo Q)
  let g := X.δ 2 (hi Q)
  have a : Starts Q f g := ⟨rfl,rfl⟩
  exact (pushout_at a).mpr ((h.post_emb f g).initial _
    ((at_under ((post p f g).app _ (cocone a)) rfl rfl).mp q))

include h in
theorem pull (q : Square.IsPullback (Q ≫ p)) : Square.IsPullback Q := by
  let f := X.δ 0 (lo Q)
  let g := X.δ 0 (hi Q)
  have a : Ends Q f g := ⟨rfl,rfl⟩
  exact (pullback_at a).mpr ((h.pre_emb f g).terminal _
    ((at_over ((pre p f g).app _ (Square.cone a)) rfl rfl).mp q))

include h in
theorem starts {f g : X _⦋1⦌} (e : Starts (Q ≫ p) (p.app _ f) (p.app _ g)) :
    Starts Q f g :=
  ⟨h.inj ((FunctorToTypes.naturality _ _ p (SimplexCategory.δ 2).op (lo Q)).trans e.1),
   h.inj ((FunctorToTypes.naturality _ _ p (SimplexCategory.δ 2).op (hi Q)).trans e.2)⟩

include h in
theorem ends {f g : X _⦋1⦌} (e : Ends (Q ≫ p) (p.app _ f) (p.app _ g)) :
    Ends Q f g :=
  ⟨h.inj ((FunctorToTypes.naturality _ _ p (SimplexCategory.δ 0).op (lo Q)).trans e.1),
   h.inj ((FunctorToTypes.naturality _ _ p (SimplexCategory.δ 0).op (hi Q)).trans e.2)⟩

end Emb

theorem edge_face (p : X ⟶ Y) (e : X _⦋1⦌) (i : Fin 2) :
    p.app _ (X.δ i e) = Y.δ i (p.app _ e) :=
  FunctorToTypes.naturality _ _ p (SimplexCategory.δ i).op e

variable {T : SSet.{u+1}} {k : Type u} [Field k] {a b : (Square.FieldNerve k) _⦋1⦌}

/-- An initial vertex downstairs which admits a comparison with a known
ambient initial cocone is initial upstairs. The comparison is inverted
via its image in the ordinary homotopy category. -/
theorem preserve_initial (t : T ⟶ under a b) {x y : T _⦋0⦌}
    (hx : RightInitial x) (hy : RightInitial y) (ha : RightInitial (t.app _ x)) :
    RightInitial (t.app _ y) := by
  obtain ⟨e,u,v⟩ := initial_edge hx y
  subst x y
  have r := iso_map t e (between_initial e hx hy)
  have s := (under_iso k (t.app _ e) (iso_map _ _ r)).2
  rw [← edge_face,← edge_face] at s
  exact s.mp ha

theorem preserve_final (t : T ⟶ Reflection.over a b) {x y : T _⦋0⦌}
    (hx : IsFinalVertex x) (hy : IsFinalVertex y) (ha : IsFinalVertex (t.app _ x)) :
    IsFinalVertex (t.app _ y) := by
  obtain ⟨e,u,v⟩ := terminal_edge hx y
  subst x y
  have r := iso_map t e (between_terminal e hy hx)
  have s := (over_iso k (t.app _ e) (iso_map _ _ r)).2
  rw [← edge_face,← edge_face] at s
  exact s.mpr ha

end GLCFoundations.PerfectNerve
