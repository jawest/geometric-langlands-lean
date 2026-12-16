import GLCSpanRead

/-! # Recover the flag and the interval bit from a mixed path -/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span
open Corner Right
variable {n m l : ℕ}

variable {i j : V.{u} n} {t s : SimplexCategoryᵒᵖ}

open scoped Classical

abbrev bump (i : V.{u} n) : V.{u} (n+1) := ULift.up i.down.succ

theorem split (x : V.{u} (n+1)) : x = first _ ∨ ∃ i, x = bump i := by
  obtain ⟨x⟩ := x
  induction x using Fin.cases with
  | zero => exact .inl rfl
  | succ i => exact .inr ⟨ULift.up i,rfl⟩

theorem flip_flip (i : V.{u} n) : flip (flip i) = i := ULift.ext _ _ (Fin.rev_rev _)

theorem cases3 (x : V.{u} (n+2)) : x = src n ∨ x = mid n ∨ ∃ i, x = tag i := by
  obtain h|⟨y,rfl⟩ := split x
  · exact .inl h
  obtain rfl|⟨i,rfl⟩ := split y
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨flip i,congrArg (fun z => bump (bump z)) (flip_flip i).symm⟩)

theorem tag_inj (h : tag i = tag j) : i = j := by
  exact le_antisymm (Fin.rev_le_rev.mp (Fin.succ_le_succ_iff.mp
    (Fin.succ_le_succ_iff.mp (show j.down.rev.succ.succ ≤ i.down.rev.succ.succ from h.ge))))
    (Fin.rev_le_rev.mp (Fin.succ_le_succ_iff.mp
      (Fin.succ_le_succ_iff.mp (show i.down.rev.succ.succ ≤ j.down.rev.succ.succ from h.le))))

def bit {x y : V.{u} (n+2)} (p : (paths x y).obj t) : (Δ[1] : SSet.{u}).obj t :=
  SSet.stdSimplex.objMk ⟨fun r => if mid n ∈ (p.obj r).I then 1 else 0, by
    intro r s h
    dsimp only
    split
    next e => rw [if_pos ((p.map (homOfLE h)).1.1 e)]
    next => exact Fin.zero_le _⟩

def undo {x : V.{u} (n+2)} (p : (paths x (tag i)).obj t) : (leg i).obj t where
  obj r := {
    I := {q | q = endPt n ∨ ∃ y, tag y ∈ (p.obj r).I ∧ old y = q}
    left := .inr ⟨i,(p.obj r).right,rfl⟩
    right := .inl rfl
    left_le := by
      rintro _ (rfl|⟨y,h,rfl⟩)
      · exact le_end _
      exact (show i.down ≤ y.down from Fin.rev_le_rev.mp (Fin.succ_le_succ_iff.mp
        (Fin.succ_le_succ_iff.mp (show y.down.rev.succ.succ ≤ i.down.rev.succ.succ from
          (p.obj r).le_right _ h))))
    le_right := fun _ _ => le_end _ }
  map f := ⟨⟨by
    rintro _ (h|⟨y,h,rfl⟩)
    · exact .inl h
    exact .inr ⟨y,(p.map f).1.1 h,rfl⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem undo_mem {x : V.{u} (n+2)} (p : (paths x (tag i)).obj t)
    (r : Fin (t.unop.len+1)) (y : V.{u} n) :
    old y ∈ ((undo p).obj r).I ↔ tag y ∈ (p.obj r).I := by
  refine ⟨?_,fun h => .inr ⟨_,h,rfl⟩⟩
  rintro (h|⟨z,h,e⟩)
  · exact (old_ne _ h).elim
  have hz : z = y := ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down e))
  exact hz ▸ h

theorem undo_route (d : Fin 2) (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    undo (route d a b) = a := by
  apply flags_ext
  intro r
  ext x
  obtain ⟨y,rfl⟩|rfl := casesPt x
  · rw [undo_mem, route_mem]
    refine ⟨?_,fun h => .inr (.inr ⟨_,h,rfl⟩)⟩
    rintro (h|⟨_,h⟩|⟨z,h,e⟩)
    · exact (not_le_of_gt (mid_tag y) (h ▸ (show pos.{u} n d ≤ mid n from Fin.le_last d))).elim
    · exact ((mid_tag y).ne h).elim
    exact tag_inj e ▸ h
  exact iff_of_true ((undo _).obj r).right (a.obj r).right

theorem bit_iff {x y : V.{u} (n+2)} (p : (paths x y).obj t) (r : Fin (t.unop.len+1)) :
    (bit p).down.toOrderHom r = 1 ↔ mid n ∈ (p.obj r).I := by
  change (if mid n ∈ (p.obj r).I then (1 : Fin 2) else 0) = 1 ↔ _
  simp

theorem bit_route (a : (leg i).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    bit (route 0 a b) = b := by
  apply ULift.ext
  apply (show ∀ (x y : t.unop ⟶ ⦋1⦌), (∀ r, x.toOrderHom r = y.toOrderHom r) → x = y from by intro x y h; ext r : 3; exact h r)
  intro r
  have h : (bit (route 0 a b)).down.toOrderHom r = 1 ↔ b.down.toOrderHom r = 1 := by
    rw [bit_iff,route_mem]
    refine ⟨?_,fun e => .inr (.inl ⟨e,rfl⟩)⟩
    rintro (h|⟨e,_⟩|⟨y,_,h⟩)
    · exact ((src_mid _).ne h).elim
    · exact e
    exact ((mid_tag y).ne h.symm).elim
  change (bit (route 0 a b)).down.toOrderHom r = b.down.toOrderHom r
  exact (show ∀ x y : Fin 2, (x = 1 ↔ y = 1) → x = y from by decide) _ _ h

theorem recover_long (p : (paths (src n) (tag i)).obj t) : route 0 (undo p) (bit p) = p := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem, bit_iff]
  constructor
  · rintro (rfl|⟨h,rfl⟩|⟨y,h,rfl⟩)
    · exact (p.obj r).left
    · exact h
    exact (undo_mem ..).mp h
  intro h
  obtain rfl|rfl|⟨y,rfl⟩ := cases3 x
  · exact .inl rfl
  · exact .inr (.inl ⟨h,rfl⟩)
  exact .inr (.inr ⟨_,(undo_mem ..).mpr h,rfl⟩)

theorem recover_short (p : (paths (mid n) (tag i)).obj t) : route 1 (undo p) (clock t 0) = p := by
  apply flags_ext
  intro r
  ext x
  rw [route_mem]
  constructor
  · rintro (rfl|⟨_,rfl⟩|⟨y,h,rfl⟩)
    · exact (p.obj r).left
    · exact (p.obj r).left
    exact (undo_mem ..).mp h
  intro h
  obtain rfl|rfl|⟨y,rfl⟩ := cases3 x
  · exact (not_le_of_gt (src_mid n) ((p.obj r).left_le _ h)).elim
  · exact .inl rfl
  exact .inr (.inr ⟨_,(undo_mem ..).mpr h,rfl⟩)

def unBlock (p : (paths (tag j) (tag i)).obj t) : (paths (old i) (old j)).obj t where
  obj r := {
    I := {q | ∃ y, tag y ∈ (p.obj r).I ∧ old y = q}
    left := ⟨i,(p.obj r).right,rfl⟩
    right := ⟨j,(p.obj r).left,rfl⟩
    left_le := by
      rintro _ ⟨y,h,rfl⟩
      exact (show i.down ≤ y.down from Fin.rev_le_rev.mp (Fin.succ_le_succ_iff.mp
        (Fin.succ_le_succ_iff.mp (show y.down.rev.succ.succ ≤ i.down.rev.succ.succ from
          (p.obj r).le_right _ h))))
    le_right := by
      rintro _ ⟨y,h,rfl⟩
      exact (show y.down ≤ j.down from Fin.rev_le_rev.mp (Fin.succ_le_succ_iff.mp
        (Fin.succ_le_succ_iff.mp (show j.down.rev.succ.succ ≤ y.down.rev.succ.succ from
          (p.obj r).left_le _ h)))) }
  map f := ⟨⟨by rintro _ ⟨y,h,rfl⟩; exact ⟨y,(p.map f).1.1 h,rfl⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem block_unBlock (p : (paths (tag j) (tag i)).obj t) : block (unBlock p) = p := by
  apply flags_ext
  intro r
  ext x
  constructor
  · rintro ⟨_,⟨y,⟨z,h,e⟩,rfl⟩,rfl⟩
    have hz : z = y := ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down e))
    subst z
    exact h
  intro h
  obtain rfl|rfl|⟨y,rfl⟩ := cases3 x
  · exact (not_le_of_gt ((src_mid n).trans (mid_tag j)) ((p.obj r).left_le _ h)).elim
  · exact (not_le_of_gt (mid_tag j) ((p.obj r).left_le _ h)).elim
  exact ⟨_,⟨y,⟨_,h,rfl⟩,rfl⟩,rfl⟩

theorem stem_unique (p : (paths (src.{u} n) (mid n)).obj t) : p = stem n t := by
  apply flags_ext
  intro r
  ext x
  obtain rfl|rfl|⟨y,rfl⟩ := cases3 x
  · exact iff_of_true (p.obj r).left ((stem n t).obj r).left
  · exact iff_of_true (p.obj r).right ((stem n t).obj r).right
  exact iff_of_false (fun h => not_le_of_gt (mid_tag y) ((p.obj r).le_right _ h))
    (fun h => not_le_of_gt (mid_tag y) (((stem n t).obj r).le_right _ h))

def casesV (M : V.{u} (n+2) → Sort*) (p : M (src n)) (q : M (mid n))
    (r : ∀ i : V.{u} n, M (tag i)) (x : V.{u} (n+2)) : M x :=
  Fin.cases (motive := fun z => M (ULift.up z)) p
    (Fin.cases (motive := fun z => M (ULift.up z.succ)) q
      (fun z => cast (congrArg (fun w => M (ULift.up w.succ.succ)) (Fin.rev_rev z))
        (r (ULift.up z.rev)))) x.down

theorem casesV_tag (M : V.{u} (n+2) → Sort*) (p : M (src n)) (q : M (mid n))
    (r : ∀ i : V.{u} n, M (tag i)) (x : V.{u} n) :
    casesV M p q r (tag x) = r x := by
  unfold casesV
  rw [Fin.cases_succ,Fin.cases_succ]
  apply eq_of_heq
  refine (cast_heq ..).trans ?_
  exact (show ∀ i j : V.{u} n, i = j → HEq (r i) (r j) from by rintro i _ rfl; rfl) _ _ (flip_flip x)

end GLCFoundations.CoherentNerve.Span
