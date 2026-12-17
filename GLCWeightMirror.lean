import GLCBKTest
/-! # A diagonal in the mixed path cube of [p] ⋆ [p]

Use the same nested subset in the two blocks, in reverse order on
the terminal block. Prefixing a path adds its reflection at the end.
-/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones
variable {m n : ℕ} {i j : V.{u} n} {t s : SimplexCategoryᵒᵖ}

abbrev left (i : V.{u} n) := act (front n n) i
abbrev right (i : V.{u} n) := act (back n n) (Span.flip i)

theorem across (i j : V.{u} n) : left i < right j := separated _ _
theorem anti (h : i ≤ j) : right j ≤ right i :=
  (act (back n n)).monotone (Fin.rev_le_rev.mpr h)

def mirror (a : (Right.leg i).obj t) : (paths (left i) (right i)).obj t where
  obj r := {
    I := {p | ∃ y, old y ∈ (a.obj r).I ∧ (left y = p ∨ right y = p)}
    left := ⟨_,(a.obj r).left,.inl rfl⟩
    right := ⟨_,(a.obj r).left,.inr rfl⟩
    left_le := by
      rintro _ ⟨y,h,rfl|rfl⟩
      · exact (act (front n n)).monotone ((a.obj r).left_le _ h)
      exact (across i y).le
    le_right := by
      rintro _ ⟨y,h,rfl|rfl⟩
      · exact (across y i).le
      exact anti ((a.obj r).left_le _ h) }
  map f := ⟨⟨by rintro _ ⟨y,h,e⟩; exact ⟨y,(a.map f).1.1 h,e⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

abbrev diag (θ : ⦋m⦌ ⟶ ⦋n⦌) := both θ (Span.turn θ)

theorem diag_left (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : V.{u} m) :
    act (diag θ) (left x) = left (act θ x) := ULift.ext _ _ (both_front _ _ _)

theorem diag_right (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : V.{u} m) :
    act (diag θ) (right x) = right (act θ x) := by
  apply ULift.ext
  refine (both_back θ (Span.turn θ) x.down.rev).trans ?_
  simp [right, Span.turn, val, Span.flip, act, OrderHom.uliftMap]

theorem mirror_push (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : V.{u} m} (a : (Right.leg x).obj t) :
    (push (act (diag θ)) (diag_left θ x) (diag_right θ x)).app t (mirror a) =
      mirror ((Span.induced θ).app t a) := by
  apply flags_ext
  intro r
  rw [push_set]
  ext p
  change (_ ∈ _ '' {p | ∃ y, old y ∈ (a.obj r).I ∧ (left y = p ∨ right y = p)}) ↔
    ∃ y, old y ∈ (((Span.induced θ).app t a).obj r).I ∧ (left y = p ∨ right y = p)
  simp only [Span.induced_mem,Set.mem_image,Set.mem_setOf_eq]
  constructor
  · rintro ⟨_,⟨y,h,rfl|rfl⟩,rfl⟩
    · exact ⟨_,⟨y,h,rfl⟩,.inl (diag_left θ y).symm⟩
    exact ⟨_,⟨y,h,rfl⟩,.inr (diag_right θ y).symm⟩
  rintro ⟨_,⟨y,h,rfl⟩,rfl|rfl⟩
  · exact ⟨_,⟨y,h,.inl rfl⟩,diag_left θ y⟩
  exact ⟨_,⟨y,h,.inr rfl⟩,diag_right θ y⟩

def ahead (a : (paths (old i) (old j)).obj t) : (paths i j).obj t where
  obj r := {
    I := {y | old y ∈ (a.obj r).I}
    left := (a.obj r).left
    right := (a.obj r).right
    left_le := fun y h => (a.obj r).left_le (old y) h
    le_right := fun y h => (a.obj r).le_right (old y) h }
  map f := ⟨⟨fun _ h => (a.map f).1.1 h⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

abbrev start (a : (paths (old i) (old j)).obj t) : (paths (left i) (left j)).obj t :=
  ((SimplicialThickening.functor (act (front n n))).map (pt i) (pt j)).app t (ahead a)

abbrev finish (a : (paths (old i) (old j)).obj t) : (paths (right j) (right i)).obj t :=
  ((SimplicialThickening.functor (act (back n n))).map (pt (Span.flip j)) (pt (Span.flip i))).app t
    (Span.backward a)

theorem mirror_join (p : (paths (old i) (old j)).obj t) (a : (Right.leg j).obj t) :
    mirror (Right.join p a) = Right.join (start p) (Right.join (mirror a) (finish p)) := by
  apply flags_ext
  intro r
  ext x
  constructor
  · rintro ⟨y,h,rfl|rfl⟩
    · rcases h with h|h
      · exact .inl ⟨y,h,rfl⟩
      exact .inr (.inl ⟨y,h,.inl rfl⟩)
    rcases h with h|h
    · exact .inr (.inr ⟨_,⟨y,h,rfl⟩,rfl⟩)
    exact .inr (.inl ⟨y,h,.inr rfl⟩)
  rintro (⟨y,h,rfl⟩|⟨y,h,e⟩|⟨_,⟨y,h,rfl⟩,rfl⟩)
  · exact ⟨y,.inl h,.inl rfl⟩
  · exact ⟨y,.inr h,e⟩
  exact ⟨y,.inl h,.inr rfl⟩

end GLCFoundations.FieldStages.Weights
