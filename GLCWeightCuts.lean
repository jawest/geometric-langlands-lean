import GLCWeightTwice
/-! # A mixed path determines an increasing last base vertex
and a decreasing first parameter vertex. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}

abbrev L (n : ℕ) (i : V.{u} p) := act (front p n) i
abbrev R (p : ℕ) (i : V.{u} n) := act (back p n) i
theorem split (i : V.{u} (n+p+1)) : (∃ x, i = L n x) ∨ (∃ y, i = R p y) := by
  rcases blocks (p := p) (n := n) i.down with ⟨x,h⟩|⟨y,h⟩
  · exact .inl ⟨ULift.up x,ULift.ext _ _ h⟩
  exact .inr ⟨ULift.up y,ULift.ext _ _ h⟩

theorem sep (i : V.{u} p) (j : V.{u} n) : L n i < R p j := separated _ _
theorem L_le {i j : V.{u} p} : L n i ≤ L n j ↔ i ≤ j := Iff.rfl
theorem R_le {i j : V.{u} n} : R p i ≤ R p j ↔ i ≤ j := Nat.add_le_add_iff_left

variable {i i' : V.{u} p} {j j' : V.{u} n}
abbrev Cross (i : V.{u} p) (j : V.{u} n) := pt (L n i) ⟶ pt (R p j)

theorem existsCuts (a : Cross i j) :
    ∃ z : V.{u} p × V.{u} n, L n z.1 ∈ a.I ∧ R p z.2 ∈ a.I ∧
      (∀ x, L n x ∈ a.I → x ≤ z.1) ∧ (∀ y, R p y ∈ a.I → z.2 ≤ y) := by
  let U := {x : V.{u} p | L n x ∈ a.I}
  let W := {y : V.{u} n | R p y ∈ a.I}
  obtain ⟨x,hx,e⟩ := Set.Finite.exists_maximal_wrt id U (Set.toFinite U) ⟨i,a.left⟩
  obtain ⟨y,hy,d⟩ := Set.Finite.exists_minimal_wrt id W (Set.toFinite W) ⟨j,a.right⟩
  exact ⟨(x,y),hx,hy, fun z h => (le_total z x).elim id
    (fun g => (show x = z from e z h g).ge), fun z h => (le_total y z).elim id
    (fun g => (show y = z from d z h g).le)⟩

abbrev cuts (a : Cross i j) := (existsCuts a).choose
theorem cuts_spec (a : Cross i j) : L n (cuts a).1 ∈ a.I ∧ R p (cuts a).2 ∈ a.I ∧
    (∀ x, L n x ∈ a.I → x ≤ (cuts a).1) ∧ (∀ y, R p y ∈ a.I → (cuts a).2 ≤ y) :=
  (existsCuts a).choose_spec

theorem cuts_left (b : pt (L n i') ⟶ pt (L n i)) (a : Cross i j) :
    cuts (i := i') (j := j) (b ≫ a) = cuts a := by
  have c := cuts_spec (i := i') (j := j) (b ≫ a)
  have d := cuts_spec a
  apply Prod.ext
  · apply le_antisymm _ (c.2.2.1 _ (.inr d.1))
    rcases c.1 with h|h
    · exact (L_le.mp (b.le_right _ h)).trans (d.2.2.1 i a.left)
    exact d.2.2.1 _ h
  apply le_antisymm (c.2.2.2 _ (.inr d.2.1))
  rcases c.2.1 with h|h
  · exact (not_lt_of_ge (b.le_right _ h) (sep i _)).elim
  exact d.2.2.2 _ h

theorem cuts_right (a : Cross i j) (b : pt (R p j) ⟶ pt (R p j')) :
    cuts (i := i) (j := j') (a ≫ b) = cuts a := by
  have c := cuts_spec (i := i) (j := j') (a ≫ b)
  have d := cuts_spec a
  apply Prod.ext
  · apply le_antisymm _ (c.2.2.1 _ (.inl d.1))
    rcases c.1 with h|h
    · exact d.2.2.1 _ h
    exact (not_lt_of_ge (b.left_le _ h) (sep _ j)).elim
  apply le_antisymm (c.2.2.2 _ (.inl d.2.1))
  rcases c.2.1 with h|h
  · exact d.2.2.2 _ h
  exact (d.2.2.2 j a.right).trans (R_le.mp (b.left_le _ h))

theorem moveL (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) (x : V.{u} p) :
    act (both f g) (L n x) = L m (act f x) := ULift.ext _ _ (both_front _ _ _)
theorem moveR (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) (y : V.{u} n) :
    act (both f g) (R p y) = R q (act g y) := ULift.ext _ _ (both_back _ _ _)

theorem cuts_map (f : ⦋p⦌ ⟶ ⦋q⦌) (g : ⦋n⦌ ⟶ ⦋m⦌) (a : Cross i j)
    (b : Cross (act f i) (act g j)) (h : b.I = act (both f g) '' a.I) :
    cuts b = (act f (cuts a).1,act g (cuts a).2) := by
  obtain ⟨xl,yr,l,r⟩ := cuts_spec b
  rw [h] at xl yr l r
  have d := cuts_spec a
  apply Prod.ext
  · apply le_antisymm _ (l _ ⟨_,d.1,moveL _ _ _⟩)
    obtain ⟨x,hx,e⟩ := xl
    rcases split x with ⟨w,rfl⟩|⟨w,rfl⟩
    · rw [moveL] at e
      exact (L_le.mp e.ge).trans ((act f).monotone (d.2.2.1 w hx))
    rw [moveR] at e
    exact (ne_of_lt (sep _ _) e.symm).elim
  apply le_antisymm (r _ ⟨_,d.2.1,moveR _ _ _⟩)
  obtain ⟨x,hx,e⟩ := yr
  rcases split x with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [moveL] at e
    exact (ne_of_lt (sep _ _) e).elim
  rw [moveR] at e
  exact ((act g).monotone (d.2.2.2 w hx)).trans (R_le.mp e.le)

theorem cuts_mirror {x : V.{u} n} (b : (Right.leg x).obj t) (r : Fin (t.unop.len+1)) :
    cuts (i := x) (j := Span.flip x) ((mirror b).obj r) =
      (act (n := n) (arr (cut b)) (ULift.up r),Span.flip (act (arr (cut b)) (ULift.up r))) := by
  let z : V.{u} n := act (arr (cut b)) (ULift.up r)
  have hz : old z ∈ (b.obj r).I := cut_mem (m := t.unop.len) b (ULift.up r)
  have h := cuts_spec (i := x) (j := Span.flip x) ((mirror b).obj r)
  apply Prod.ext
  · apply le_antisymm _ (h.2.2.1 z ⟨z,hz,.inl rfl⟩)
    obtain ⟨y,hy,e|e⟩ := h.1
    · exact (L_le.mp e.ge).trans (le_cut (m := t.unop.len) b (ULift.up r) hy)
    exact (ne_of_lt (sep _ _) e.symm).elim
  apply le_antisymm (h.2.2.2 _ ⟨z,hz,.inr rfl⟩)
  obtain ⟨y,hy,e|e⟩ := h.2.1
  · exact (ne_of_lt (sep _ _) e).elim
  exact le_trans (show Span.flip z ≤ Span.flip y from Fin.rev_le_rev.mpr
    (le_cut (m := t.unop.len) b (ULift.up r) hy)) (R_le.mp e.le)

end GLCFoundations.FieldStages.Weights
