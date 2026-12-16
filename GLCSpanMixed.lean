import GLCSpanUnder

/-! # The mixed corner of a morphism of cocones

For each subset of the source block, pass through those vertices on
the way to the target, independently of the bit for the span edge.
The empty subset reads the target triangle. -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


abbrev Box (n : ℕ) := Cube.cube (V.{u} n)
abbrev endTag (n : ℕ) := act (tailBlock (n+1)) (endPt.{u} n)
abbrev node (i : V.{u} n) := act (tailBlock (n+1)) (old i)
abbrev raise (θ : ⦋m⦌ ⟶ ⦋n⦌) := act.{u} (shift (shift (Right.extend θ)))

def image (θ : ⦋m⦌ ⟶ ⦋n⦌) : Box.{u} m ⟶ Box n where
  app _ a := ⟨fun r => act θ '' a r, fun _ _ h => Set.image_mono (a.monotone h)⟩
  naturality _ _ _ := rfl

theorem raise_node (θ : ⦋m⦌ ⟶ ⦋n⦌) (i : V.{u} m) :
    raise θ (node i) = node (act θ i) := by
  apply ULift.ext
  simp [raise, node, act, tailBlock, shift, old, OrderHom.uliftMap]
  exact extend_old θ i.down

theorem raise_end (θ : ⦋m⦌ ⟶ ⦋n⦌) : raise θ (endTag.{u} m) = endTag n := by
  apply ULift.ext
  change (shift (shift (Right.extend θ))).toOrderHom (Fin.last (m+1)).succ.succ = (Fin.last (n+1)).succ.succ
  simp only [shift, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk, Fin.cons_succ, Fin.succ_inj]
  exact extend_tip θ

theorem raise_pos (θ : ⦋m⦌ ⟶ ⦋n⦌) (d : Fin 2) :
    raise θ (pos.{u} (m+1) d) = pos (n+1) d := by fin_cases d <;> rfl

def mixed (d : Fin 2) (a : (Box.{u} n).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    (paths (pos (n+1) d) (endTag n)).obj t where
  obj r := {
    I := {p | pos (n+1) d = p ∨ (b.down.toOrderHom r = 1 ∧ mid (n+1) = p) ∨
      (∃ y ∈ a r, node y = p) ∨ endTag n = p}
    left := .inl rfl
    right := .inr (.inr (.inr rfl))
    left_le := by
      have h : pos.{u} (n+1) d ≤ mid (n+1) := Fin.le_last d
      rintro _ (rfl|⟨_,rfl⟩|⟨y,_,rfl⟩|rfl)
      · exact le_refl _
      · exact h
      · exact h.trans (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
      exact h.trans (Fin.succ_le_succ_iff.mpr (Fin.zero_le _))
    le_right := fun x _ => Fin.le_last x.down }
  map {r s} f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (h|⟨h,rfl⟩|⟨y,hy,rfl⟩|h)
    · exact .inl h
    · exact .inr (.inl ⟨le_antisymm (Fin.le_last _) (h.ge.trans
        (b.down.toOrderHom.monotone (leOfHom f))),rfl⟩)
    · exact .inr (.inr (.inl ⟨y,a.monotone (leOfHom f) hy,rfl⟩))
    exact .inr (.inr (.inr h))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem mixed_mem (d : Fin 2) (a : (Box.{u} n).obj t) (b : (Δ[1] : SSet.{u}).obj t)
    (r : Fin (t.unop.len+1)) (p : V.{u} (n+3)) :
    p ∈ ((mixed d a b).obj r).I ↔ pos (n+1) d = p ∨ (b.down.toOrderHom r = 1 ∧ mid (n+1) = p) ∨
      (∃ y ∈ a r, node y = p) ∨ endTag n = p := Iff.rfl

theorem mixed_natural (θ : ⦋m⦌ ⟶ ⦋n⦌) (d : Fin 2)
    (a : (Box.{u} m).obj t) (b : (Δ[1] : SSet.{u}).obj t) :
    (push (raise θ) (raise_pos θ d) (raise_end θ)).app t (mixed d a b) =
      mixed d ((image θ).app t a) b := by
  apply flags_ext
  intro r
  ext p
  rw [push_set, mixed_mem]
  constructor
  · rintro ⟨_,h0,rfl⟩
    rcases (mixed_mem ..).mp h0 with rfl|⟨h,rfl⟩|⟨y,h,rfl⟩|rfl
    · exact .inl (raise_pos θ d).symm
    · exact .inr (.inl ⟨h,rfl⟩)
    · exact .inr (.inr (.inl ⟨_,⟨_,h,rfl⟩,(raise_node θ y).symm⟩))
    exact .inr (.inr (.inr (raise_end θ).symm))
  rintro (rfl|⟨h,rfl⟩|⟨_,⟨y,h,rfl⟩,rfl⟩|rfl)
  · exact ⟨_,(mixed_mem ..).mpr (.inl rfl),raise_pos θ d⟩
  · exact ⟨mid (m+1),(mixed_mem ..).mpr (.inr (.inl ⟨h,rfl⟩)),rfl⟩
  · exact ⟨_,(mixed_mem ..).mpr (.inr (.inr (.inl ⟨y,h,rfl⟩))),raise_node θ y⟩
  exact ⟨_,(mixed_mem ..).mpr (.inr (.inr (.inr rfl))),raise_end θ⟩

def empty (n : ℕ) (t : SimplexCategoryᵒᵖ) : (Box.{u} n).obj t := OrderHom.const _ ∅

theorem mixed_empty (d : Fin 2) (b : (Δ[1] : SSet.{u}).obj t) :
    mixed d (empty n t) b =
      (push (act (shift (shift (tip n)))) (show act (shift (shift (tip n))) (pos 0 d) = pos (n+1) d by fin_cases d <;> rfl)
        (show act (shift (shift (tip n))) (tag (first 0)) = endTag n by rfl)).app t (route (i := first 0) d (direct t) b) := by
  apply flags_ext
  intro r
  ext p
  rw [mixed_mem, push_set]
  let q := act.{u} (shift (shift (tip n)))
  have h : q (pos 0 d) = pos (n+1) d := by fin_cases d <;> rfl
  change _ ↔ p ∈ q '' ((route (i := first 0) d (direct t) b).obj r).I
  constructor
  · rintro (rfl|⟨e,rfl⟩|⟨_,e,_⟩|rfl)
    · exact ⟨_,.inl rfl,h⟩
    · exact ⟨_,.inr (.inl ⟨e,rfl⟩),rfl⟩
    · exact e.elim
    exact ⟨_,.inr (.inr ⟨first 0,Set.mem_univ _,rfl⟩),rfl⟩
  rintro ⟨_,rfl|⟨e,rfl⟩|⟨⟨y⟩,_,rfl⟩,rfl⟩
  · exact .inl h.symm
  · exact .inr (.inl ⟨e,rfl⟩)
  fin_cases y
  exact .inr (.inr (.inr rfl))

end GLCFoundations.CoherentNerve.Span.Under
