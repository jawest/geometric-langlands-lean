import GLCSpanCube

/-!
# Splitting at any common source vertex of a nonempty flag

The suffix reads the right mapping simplex. Prefixes collapse onto
the source triangle. The split works even when the least vertex
changes during the flag or an ordinal map identifies vertices.
-/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


variable {i j : V.{u} n} {a : (Box.{u} n).obj t}
abbrev Through (a : (Box.{u} n).obj t) (i : V.{u} n) := ∀ r, i ∈ a r

def suffix (h : Through a i) : (leg i).obj t where
  obj r := {
    I := {p | (∃ y ∈ a r, i ≤ y ∧ old y = p) ∨ endPt n = p}
    left := .inl ⟨_,h r,le_rfl,rfl⟩
    right := .inr rfl
    left_le := by
      rintro _ (⟨y,_,e,rfl⟩|rfl)
      · exact e
      exact le_end _
    le_right := fun _ _ => le_end _ }
  map f := ⟨⟨by
    rintro _ (⟨y,e,k,rfl⟩|e)
    · exact .inl ⟨y,a.monotone (leOfHom f) e,k,rfl⟩
    exact .inr e⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem suffix_image (h : Through a i) (θ : ⦋n⦌ ⟶ ⦋m⦌) :
    (induced θ).app t (suffix h) =
      suffix (a := (image θ).app t a) (i := act θ i) (fun r => ⟨_,h r,rfl⟩) := by
  apply flags_ext
  intro r
  unfold induced
  rw [push_set]
  ext p
  constructor
  · rintro ⟨_,⟨y,e,k,rfl⟩|rfl,rfl⟩
    · exact .inl ⟨_,⟨y,e,rfl⟩,(act θ).monotone k,(act_old θ y).symm⟩
    exact .inr (act_end θ).symm
  rintro (⟨_,⟨y,e,rfl⟩,k,rfl⟩|rfl)
  · rcases le_total i y with f|f
    · exact ⟨_,.inl ⟨y,e,f,rfl⟩,act_old θ y⟩
    rw [← le_antisymm k ((act θ).monotone f)]
    exact ⟨_,.inl ⟨i,h r,le_rfl,rfl⟩,act_old θ i⟩
  exact ⟨_,.inr rfl,act_end θ⟩

theorem suffix_agree {K : SSet.{u}} (z : Family K n) (h : Through a i) (k : Through a j) :
    (z.maps i).app t (suffix h) = (z.maps j).app t (suffix k) := by
  suffices aux : ∀ (i j : V.{u} n) (h : Through a i) (k : Through a j), i ≤ j →
      (z.maps i).app t (suffix h) = (z.maps j).app t (suffix k) from
    (le_total i j).elim (aux i j h k) (fun e => (aux j i k h e).symm)
  intro i j h k e
  let p : (paths (old i) (old j)).obj t := {
    obj := fun r => {
      I := {p | ∃ y ∈ a r, i ≤ y ∧ y ≤ j ∧ old y = p}
      left := ⟨i,h r,le_rfl,e,rfl⟩
      right := ⟨j,k r,e,le_rfl,rfl⟩
      left_le := by rintro _ ⟨y,_,b,_,rfl⟩; exact b
      le_right := by rintro _ ⟨y,_,_,b,rfl⟩; exact b }
    map := fun f => ⟨⟨by
      rintro _ ⟨y,b,c,d,rfl⟩
      exact ⟨y,a.monotone (leOfHom f) b,c,d,rfl⟩⟩⟩
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ => Subsingleton.elim _ _ }
  rw [← z.prepend i j t p (suffix k)]
  apply congrArg ((z.maps i).app t)
  apply flags_ext
  intro r
  ext x
  constructor
  · rintro (⟨y,b,c,rfl⟩|rfl)
    · exact (le_total y j).elim (fun l => .inl ⟨y,b,c,l,rfl⟩) (fun l => .inr (.inl ⟨y,b,l,rfl⟩))
    exact .inr (.inr rfl)
  rintro (⟨y,b,c,_,rfl⟩|⟨y,b,c,rfl⟩|rfl)
  · exact .inl ⟨y,b,c,rfl⟩
  · exact .inl ⟨y,b,e.trans c,rfl⟩
  exact .inr rfl

abbrev liftPt (i : V.{u} n) := act (tailBlock n) i

def lead (h : Through a i) (d : Fin 2) (b : (Δ[1] : SSet.{u}).obj t) :
    (paths (pos n d) (liftPt i)).obj t where
  obj r := {
    I := {p | pos n d = p ∨ (b.down.toOrderHom r = 1 ∧ mid n = p) ∨
      ∃ y ∈ a r, y ≤ i ∧ liftPt y = p}
    left := .inl rfl
    right := .inr (.inr ⟨_,h r,le_rfl,rfl⟩)
    left_le := by
      have e : pos.{u} n d ≤ mid n := Fin.le_last d
      rintro _ (rfl|⟨_,rfl⟩|⟨y,_,_,rfl⟩)
      · exact le_refl _
      · exact e
      exact e.trans (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
    le_right := by
      have e : mid n ≤ liftPt i := Fin.succ_le_succ_iff.mpr (Fin.zero_le _)
      rintro _ (rfl|⟨_,rfl⟩|⟨y,_,u,rfl⟩)
      · exact (show pos.{u} n d ≤ mid n from Fin.le_last d).trans e
      · exact e
      exact (act (tailBlock n)).monotone u }
  map {r s} f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (e|⟨e,rfl⟩|⟨y,hy,k,rfl⟩)
    · exact .inl e
    · exact .inr (.inl ⟨le_antisymm (Fin.le_last _) (e.ge.trans
        (b.down.toOrderHom.monotone (leOfHom f))),rfl⟩)
    exact .inr (.inr ⟨y,a.monotone (leOfHom f) hy,k,rfl⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem mixed_split (h : Through a i) (d : Fin 2) (b : (Δ[1] : SSet.{u}).obj t) :
    mixed d a b = Right.join
      ((push (act (shift (shift (initial n))))
        (show act (shift (shift (initial n))) (pos n d) = pos (n+1) d by fin_cases d <;> rfl)
        (show act (shift (shift (initial n))) (liftPt i) = node i by rfl)).app t (lead h d b))
      (((SimplicialThickening.functor (act (tailBlock (n+1)))).map
        (pt (old i)) (pt (endPt n))).app t (suffix h)) := by
  apply flags_ext
  intro r
  ext p
  let q := act.{u} (shift (shift (initial n)))
  have e : q (pos n d) = pos (n+1) d := by fin_cases d <;> rfl
  rw [mixed_mem]
  change _ ↔ p ∈ ((push _ _ _).app t (lead h d b) |>.obj r).I ∨
    p ∈ act (tailBlock (n+1)) '' ((suffix h).obj r).I
  rw [push_set]
  constructor
  · rintro (rfl|⟨u,rfl⟩|⟨y,hy,rfl⟩|rfl)
    · exact .inl ⟨_,.inl rfl,e⟩
    · exact .inl ⟨_,.inr (.inl ⟨u,rfl⟩),rfl⟩
    · rcases le_total y i with l|l
      · exact .inl ⟨_,.inr (.inr ⟨y,hy,l,rfl⟩),rfl⟩
      exact .inr ⟨_,.inl ⟨y,hy,l,rfl⟩,rfl⟩
    exact .inr ⟨_,.inr rfl,rfl⟩
  rintro (⟨_,rfl|⟨u,rfl⟩|⟨y,hy,_,rfl⟩,rfl⟩|⟨_,⟨y,hy,_,rfl⟩|rfl,rfl⟩)
  · exact .inl e.symm
  · exact .inr (.inl ⟨u,rfl⟩)
  · exact .inr (.inr (.inl ⟨y,hy,rfl⟩))
  · exact .inr (.inr (.inl ⟨y,hy,rfl⟩))
  exact .inr (.inr (.inr rfl))

theorem lead_collapse (h : Through a i) (d : Fin 2) (b : (Δ[1] : SSet.{u}).obj t) :
    (push (act (shift (shift (collapse n))))
        (show act (shift (shift (collapse n))) (pos n d) = pos 0 d by fin_cases d <;> rfl)
        (show act (shift (shift (collapse n))) (liftPt i) = tag (first 0) by rfl)).app t (lead h d b) =
      route (i := first 0) d (direct t) b := by
  apply flags_ext
  intro r
  ext p
  rw [push_set,route_mem]
  have e : act.{u} (shift (shift (collapse n))) (pos n d) = pos 0 d := by fin_cases d <;> rfl
  constructor
  · rintro ⟨_,rfl|⟨u,rfl⟩|⟨y,hy,_,rfl⟩,rfl⟩
    · exact .inl e.symm
    · exact .inr (.inl ⟨u,rfl⟩)
    exact .inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩)
  rintro (rfl|⟨u,rfl⟩|⟨⟨y⟩,_,rfl⟩)
  · exact ⟨_,.inl rfl,e⟩
  · exact ⟨_,.inr (.inl ⟨u,rfl⟩),rfl⟩
  fin_cases y
  exact ⟨_,.inr (.inr ⟨i,h r,le_rfl,rfl⟩),rfl⟩

end GLCFoundations.CoherentNerve.Span.Under
