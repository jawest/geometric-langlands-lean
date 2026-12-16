import GLCSpanJoin

/-! # Mixed path coordinates of an edge joined to a constant block -/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span
open Corner Right
variable {n m l : ℕ}

variable {i j : V.{u} n} {t s : SimplexCategoryᵒᵖ}

abbrev src (n : ℕ) := first.{u} (n+2)
abbrev mid (n : ℕ) : V.{u} (n+2) := ULift.up (Fin.succ 0)
abbrev tag (i : V.{u} n) : V.{u} (n+2) := ULift.up i.down.rev.succ.succ
abbrev flip (i : V.{u} n) : V.{u} n := ULift.up i.down.rev
abbrev pos (n : ℕ) (d : Fin 2) := act (base n) (ULift.up.{u} d)
abbrev clock (t : SimplexCategoryᵒᵖ) (d : Fin 2) := SSet.stdSimplex.const.{u} 1 d t

theorem tag_anti (h : i ≤ j) : tag j ≤ tag i :=
  Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr h))

theorem mid_tag (i : V.{u} n) : mid n < tag i := Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)
theorem src_mid (n : ℕ) : src.{u} n < mid n := Fin.succ_pos _

abbrev action (θ : ⦋m⦌ ⟶ ⦋n⦌) := act.{u} (shift (shift (turn θ)))

theorem action_pos (θ : ⦋m⦌ ⟶ ⦋n⦌) (d : Fin 2) :
    action θ (pos.{u} m d) = pos n d := by fin_cases d <;> rfl

theorem action_tag (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : V.{u} m) :
    action θ (tag x) = tag (act θ x) := by
  apply ULift.ext
  simp [action, act, tag, shift, turn, OrderHom.uliftMap]

abbrev induced (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : V.{u} m} :=
  push (act (extend θ)) (act_old θ x) (act_end θ)

theorem induced_mem (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : V.{u} m} (a : (leg x).obj t)
    (r : Fin (t.unop.len+1)) (y : V.{u} n) :
    old y ∈ (((induced θ).app t a).obj r).I ↔
      ∃ w, old w ∈ (a.obj r).I ∧ act θ w = y := by
  unfold induced
  rw [push_set]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨w,rfl⟩|rfl := casesPt p
    · rw [act_old] at e
      exact ⟨w,hp,ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down e))⟩
    rw [act_end] at e
    exact (old_ne _ e.symm).elim
  rintro ⟨w,h,rfl⟩
  exact ⟨_,h,act_old _ _⟩

/-- The initial point is d. The extra bit records passage through vertex 1.
The remaining vertices are those in the reversed flag. -/
def route (d : Fin 2) (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    (paths (pos n d) (tag i)).obj t where
  obj r := {
    I := {p | pos n d = p ∨ (b.down.toOrderHom r = 1 ∧ mid n = p) ∨
      ∃ y, old y ∈ (a.obj r).I ∧ tag y = p}
    left := .inl rfl
    right := .inr (.inr ⟨_,(a.obj r).left,rfl⟩)
    left_le := by
      have h : pos.{u} n d ≤ mid n := Fin.le_last d
      rintro _ (rfl|⟨_,rfl⟩|⟨y,_,rfl⟩)
      · exact le_refl _
      · exact h
      exact h.trans (mid_tag y).le
    le_right := by
      rintro _ (rfl|⟨_,rfl⟩|⟨y,hy,rfl⟩)
      · exact (show pos.{u} n d ≤ mid n from Fin.le_last d).trans (mid_tag i).le
      · exact (mid_tag i).le
      exact tag_anti ((a.obj r).left_le _ hy) }
  map {r s} f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (h|⟨h,rfl⟩|⟨y,hy,rfl⟩)
    · exact .inl h
    · exact .inr (.inl ⟨le_antisymm (Fin.le_last _) (h.ge.trans
        (b.down.toOrderHom.monotone (leOfHom f))),rfl⟩)
    exact .inr (.inr ⟨y,(a.map f).1.1 hy,rfl⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem route_mem (d : Fin 2) (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t)
    (r : Fin (t.unop.len+1)) (p : V.{u} (n+2)) :
    p ∈ ((route d a b).obj r).I ↔ pos n d = p ∨ (b.down.toOrderHom r = 1 ∧ mid n = p) ∨
      ∃ y, old y ∈ (a.obj r).I ∧ tag y = p := Iff.rfl

theorem route_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) {x : V.{u} m} (d : Fin 2)
    (a : (leg x).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    (push (action θ) (action_pos θ d) (action_tag θ x)).app t (route d a b) =
      route d ((induced θ).app t a) b := by
  apply flags_ext
  intro r
  ext p
  rw [push_set, route_mem]
  constructor
  · rintro ⟨_,h0,rfl⟩
    rcases (route_mem ..).mp h0 with rfl|⟨h,rfl⟩|⟨y,h,rfl⟩
    · exact .inl (action_pos θ d).symm
    · exact .inr (.inl ⟨h,rfl⟩)
    exact .inr (.inr ⟨_,(induced_mem ..).mpr ⟨_,h,rfl⟩,(action_tag θ y).symm⟩)
  rintro (rfl|⟨h,rfl⟩|⟨y,h,rfl⟩)
  · exact ⟨_,(route_mem ..).mpr (.inl rfl),action_pos θ d⟩
  · exact ⟨mid m,(route_mem ..).mpr (.inr (.inl ⟨h,rfl⟩)),rfl⟩
  obtain ⟨w,hw,rfl⟩ := (induced_mem ..).mp h
  exact ⟨_,(route_mem ..).mpr (.inr (.inr ⟨w,hw,rfl⟩)),action_tag θ w⟩

def backward (a : (paths (old i) (old j)).obj t) : (paths (flip j) (flip i)).obj t where
  obj r := {
    I := {p | ∃ y, old y ∈ (a.obj r).I ∧ flip y = p}
    left := ⟨_,(a.obj r).right,rfl⟩
    right := ⟨_,(a.obj r).left,rfl⟩
    left_le := by
      rintro _ ⟨y,h,rfl⟩
      exact Fin.rev_le_rev.mpr (show y.down ≤ j.down from (a.obj r).le_right _ h)
    le_right := by
      rintro _ ⟨y,h,rfl⟩
      exact Fin.rev_le_rev.mpr (show i.down ≤ y.down from (a.obj r).left_le _ h) }
  map f := ⟨⟨by rintro _ ⟨y,h,rfl⟩; exact ⟨y,(a.map f).1.1 h,rfl⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

abbrev block (a : (paths (old i) (old j)).obj t) : (paths (tag j) (tag i)).obj t :=
  ((SimplicialThickening.functor (act (tailBlock n))).map (pt (flip j)) (pt (flip i))).app t
    (backward a)

theorem route_join (d : Fin 2) (p : (paths (old i) (old j)).obj t)
    (a : (leg j).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    route d (Right.join p a) b = Right.join (route d a b) (block p) := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem]
  change _ ↔ x ∈ ((route d a b).obj r).I ∨ x ∈ ((block p).obj r).I
  rw [route_mem]
  constructor
  · rintro (h|h|⟨y,h,rfl⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    rcases h with h|h
    · exact .inr ⟨_,⟨y,h,rfl⟩,rfl⟩
    exact .inl (.inr (.inr ⟨_,h,rfl⟩))
  rintro ((h|h|⟨y,h,rfl⟩)|⟨_,⟨y,h,rfl⟩,rfl⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨_,.inr h,rfl⟩)
  exact .inr (.inr ⟨_,.inl h,rfl⟩)

def direct (t : SimplexCategoryᵒᵖ) : (long.{u} 1).obj t :=
  (CategoryTheory.Functor.const _).obj (show pt (first.{u} 1) ⟶ pt (last 1) from
    { I := Set.univ
      left_le := fun x _ => Fin.zero_le x.down
      le_right := fun x _ => Fin.le_last x.down })

abbrev stem (n : ℕ) (t : SimplexCategoryᵒᵖ) : (paths (src.{u} n) (mid n)).obj t :=
  ((SimplicialThickening.functor (act (base n))).map (pt (first 1)) (pt (last 1))).app t (direct t)

theorem route_end (a : (leg i).obj t) :
    route 0 a (clock t 1) = Right.join (stem n t) (route 1 a (clock t 0)) := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem]
  change _ ↔ (∃ y : V.{u} 1, y ∈ Set.univ ∧ act (base n) y = x) ∨
    x ∈ ((route 1 a (clock t 0)).obj r).I
  rw [route_mem]
  constructor
  · rintro (rfl|⟨_,rfl⟩|h)
    · exact .inl ⟨first 1,Set.mem_univ _,rfl⟩
    · exact .inr (.inl rfl)
    exact .inr (.inr (.inr h))
  rintro (⟨⟨y⟩,_,rfl⟩|rfl|⟨_,rfl⟩|h)
  · fin_cases y
    · exact .inl rfl
    exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inl ⟨rfl,rfl⟩)
  exact .inr (.inr h)

def diagonal (a : (leg i).obj t) : (paths (first (n+1)) (ULift.up i.down.rev.succ)).obj t where
  obj r := {
    I := {p | first (n+1) = p ∨ ∃ y : V.{u} n, old y ∈ (a.obj r).I ∧ ULift.up y.down.rev.succ = p}
    left := .inl rfl
    right := .inr ⟨i,(a.obj r).left,rfl⟩
    left_le := fun x _ => Fin.zero_le x.down
    le_right := by
      rintro _ (rfl|⟨y,h,rfl⟩)
      · exact Fin.zero_le _
      exact Fin.succ_le_succ_iff.mpr (Fin.rev_le_rev.mpr
        (show i.down ≤ y.down from (a.obj r).left_le _ h)) }
  map f := ⟨⟨by
    rintro _ (h|⟨y,h,rfl⟩)
    · exact .inl h
    exact .inr ⟨y,(a.map f).1.1 h,rfl⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem route_start (a : (leg i).obj t) :
    route 0 a (clock t 0) =
      ((SimplicialThickening.functor (act (seam n))).map (pt (first (n+1)))
        (pt (ULift.up i.down.rev.succ))).app t (diagonal a) := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem]
  change _ ↔ x ∈ act (seam n) '' ((diagonal a).obj r).I
  constructor
  · rintro (rfl|⟨h,_⟩|⟨y,h,rfl⟩)
    · exact ⟨_,.inl rfl,rfl⟩
    · exact ((show (0 : Fin 2) ≠ 1 by decide) h).elim
    exact ⟨_,.inr ⟨y,h,rfl⟩,rfl⟩
  rintro ⟨_,rfl|⟨y,h,rfl⟩,rfl⟩
  · exact .inl rfl
  exact .inr (.inr ⟨y,h,rfl⟩)

end GLCFoundations.CoherentNerve.Span
