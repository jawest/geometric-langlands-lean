import GLCSpanAppend

/-! # Recovering all mixed paths by deleting the span and the final vertex -/
open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Span.Under
open Corner Right
variable {n m l : ℕ} {t s : SimplexCategoryᵒᵖ}


open EndpointPath
variable {x y : V.{u} (n+3)} {i j : V.{u} n}

def strip (p : (paths x y).obj t) : (Box.{u} n).obj t where
  toFun r := {j | node j ∈ (p.obj r).I}
  monotone' := fun _ _ h _ e => (p.map (homOfLE h)).1.1 e

theorem mid_node (i : V.{u} n) : mid (n+1) < node i :=
  Fin.succ_lt_succ_iff.mpr (Fin.succ_pos _)

theorem node_lt (i : V.{u} n) : node i < endTag n :=
  Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i.down))

theorem node_le : node i ≤ node j ↔ i ≤ j := by
  exact Fin.succ_le_succ_iff.trans Fin.succ_le_succ_iff

theorem split3 (x : V.{u} (n+2)) : x = src n ∨ x = mid n ∨ ∃ i, x = liftPt i := by
  obtain rfl|rfl|⟨i,rfl⟩ := cases3 x
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨flip i,rfl⟩)

theorem split4 (x : V.{u} (n+3)) :
    x = src (n+1) ∨ x = mid (n+1) ∨ (∃ i, x = node i) ∨ x = endTag n := by
  obtain rfl|rfl|⟨i,rfl⟩ := split3 x
  · exact .inl rfl
  · exact .inr (.inl rfl)
  obtain ⟨i,rfl⟩|rfl := casesPt i
  · exact .inr (.inr (.inl ⟨i,rfl⟩))
  exact .inr (.inr (.inr rfl))

theorem strip_mixed (d : Fin 2) (a : (Box.{u} n).obj t) (b : I.{u}.obj t) :
    strip (mixed d a b) = a := by
  apply OrderHom.ext
  funext r
  ext i
  change node i ∈ ((mixed d a b).obj r).I ↔ _
  rw [mixed_mem]
  refine ⟨?_,fun h => .inr (.inr (.inl ⟨_,h,rfl⟩))⟩
  rintro (e|⟨_,e⟩|⟨j,h,e⟩|e)
  · exact (not_le_of_gt (mid_node i) (e ▸ (show pos.{u} (n+1) d ≤ mid (n+1) from Fin.le_last d))).elim
  · exact ((mid_node i).ne e).elim
  · exact (le_antisymm (node_le.mp e.le) (node_le.mp e.ge)) ▸ h
  exact ((node_lt i).ne e.symm).elim

private theorem bit_ext {a b : I.{u}.obj t}
    (h : ∀ r, a.down.toOrderHom r = 1 ↔ b.down.toOrderHom r = 1) : a = b := by
  apply ULift.ext
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext r
  have e := h r
  change a.down.toOrderHom r = b.down.toOrderHom r
  revert e
  generalize a.down.toOrderHom r = c
  generalize b.down.toOrderHom r = d
  fin_cases c <;> fin_cases d <;> decide

theorem bit_mixed (a : (Box.{u} n).obj t) (b : I.{u}.obj t) : bit (mixed 0 a b) = b := by
  apply bit_ext
  intro r
  rw [bit_iff,mixed_mem]
  refine ⟨?_,fun h => .inr (.inl ⟨h,rfl⟩)⟩
  rintro (e|⟨h,_⟩|⟨j,_,e⟩|e)
  · exact ((src_mid _).ne e).elim
  · exact h
  · exact ((mid_node j).ne e.symm).elim
  exact (((mid_node (first n)).trans (node_lt _)).ne e.symm).elim

theorem mixed_long (p : (paths (src (n+1)) (endTag.{u} n)).obj t) :
    mixed 0 (strip p) (bit p) = p := by
  apply flags_ext
  intro r
  ext u
  rw [mixed_mem,bit_iff]
  constructor
  · rintro (rfl|⟨e,rfl⟩|⟨y,h,rfl⟩|rfl)
    · exact (p.obj r).left
    · exact e
    · exact h
    exact (p.obj r).right
  intro h
  rcases split4 u with rfl|rfl|⟨i,rfl⟩|rfl
  · exact .inl rfl
  · exact .inr (.inl ⟨h,rfl⟩)
  · exact .inr (.inr (.inl ⟨i,h,rfl⟩))
  exact .inr (.inr (.inr rfl))

theorem mixed_short (p : (paths (mid (n+1)) (endTag.{u} n)).obj t) :
    mixed 1 (strip p) (clock t 0) = p := by
  apply flags_ext
  intro r
  ext u
  rw [mixed_mem]
  constructor
  · rintro (rfl|⟨_,rfl⟩|⟨y,h,rfl⟩|rfl)
    · exact (p.obj r).left
    · exact (p.obj r).left
    · exact h
    exact (p.obj r).right
  intro h
  rcases split4 u with rfl|rfl|⟨i,rfl⟩|rfl
  · exact (not_le_of_gt (src_mid _) ((p.obj r).left_le _ h)).elim
  · exact .inl rfl
  · exact .inr (.inr (.inl ⟨i,h,rfl⟩))
  exact .inr (.inr (.inr rfl))

theorem strip_join (p : (paths x (node i)).obj t) (q : (paths (node i) (endTag n)).obj t) :
    Through (strip (Right.join p q)) i ∧ Through (strip q) i ∧
    ∀ r j, i ≤ j → (j ∈ strip (Right.join p q) r ↔ j ∈ strip q r) := by
  refine ⟨fun r => .inr (q.obj r).left,fun r => (q.obj r).left,?_⟩
  intro r j h
  refine ⟨?_,fun e => .inr e⟩
  rintro (e|e)
  · obtain rfl := le_antisymm h (node_le.mp ((p.obj r).le_right _ e))
    exact (q.obj r).left
  exact e

theorem bit_join (p : (paths x (node i)).obj t) (q : (paths (node i) (endTag n)).obj t) :
    bit (Right.join p q) = bit p := by
  apply bit_ext
  intro r
  rw [bit_iff, bit_iff]
  exact or_iff_left (fun h => not_le_of_gt (mid_node i) ((q.obj r).left_le _ h))

theorem strip_stem (p : (paths (src (n+1)) (mid (n+1))).obj t)
    (q : (paths (mid (n+1)) (endTag.{u} n)).obj t) :
    strip (Right.join p q) = strip q ∧ bit (Right.join p q) = clock t 1 := by
  constructor
  · apply OrderHom.ext
    funext r
    ext j
    exact or_iff_right (fun h => not_le_of_gt (mid_node j) ((p.obj r).le_right _ h))
  apply bit_ext
  intro r
  exact iff_of_true ((bit_iff ..).mpr (.inl (p.obj r).right)) rfl

def Coherent {K : SSet.{u}} (A : Box.{u} n ⟶ K) : Prop :=
  ∀ {t} (a b : (Box.{u} n).obj t) (i : V.{u} n), Through a i → Through b i →
    (∀ r j, i ≤ j → (j ∈ a r ↔ j ∈ b r)) → A.app t a = A.app t b

end GLCFoundations.CoherentNerve.Span.Under
