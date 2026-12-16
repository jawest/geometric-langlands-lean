import GLCRightComparison

/-!
# A switch between flags of last vertices and flags of paths

For a flag a and a set of indices S, use the peaks of the paths indexed by S
until the time at max S switches to one. Then use the whole path at max S.
All sets contain the initial vertex and the tip. Changing vertices below
a common intermediate vertex has no effect on compatible families.
-/

open CategoryTheory Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.CoherentNerve.Right.Prism
open Corner
variable {n m d l : ℕ} {i i' : V.{u} n} {j j' : V.{u} m} {K L : SSet.{u}}

abbrev Has (a : (leg i) _⦋m⦌) (r : V.{u} m) (x : V.{u} n) :=
  old x ∈ (a.obj r.down).I

theorem grows (a : (leg i) _⦋m⦌) {r s : V.{u} m} (h : r ≤ s) {x : V.{u} n} :
    Has a r x → Has a s x := fun hx => (a.map (homOfLE (show r.down ≤ s.down from h))).1.1 hx

theorem has_ext {a b : (leg i) _⦋m⦌} (e : ∀ r x, Has a r x ↔ Has b r x) : a = b := by
  apply flags_ext
  intro r
  ext x
  obtain ⟨y,rfl⟩|rfl := casesPt x
  · exact e (ULift.up r) y
  exact iff_of_true (a.obj r).right (b.obj r).right

private def before (a : (leg i) _⦋m⦌) (c : V.{u} n) (h : ∀ r, Has a r c) :
    (paths (old i) (old c)) _⦋m⦌ where
  obj r := {
    I := (a.obj r).I ∩ Set.Iic (old c)
    left := ⟨(a.obj r).left, (a.obj r).left_le _ (h (ULift.up r))⟩
    right := ⟨h (ULift.up r), le_refl (old c)⟩
    left_le := fun _ hx => (a.obj r).left_le _ hx.1
    le_right := fun _ hx => hx.2 }
  map f := ⟨⟨fun _ hx => ⟨(a.map f).1.1 hx.1,hx.2⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def after (a : (leg i) _⦋m⦌) (c : V.{u} n) (h : ∀ r, Has a r c) :
    (leg c) _⦋m⦌ where
  obj r := {
    I := (a.obj r).I ∩ Set.Ici (old c)
    left := ⟨h (ULift.up r), le_refl (old c)⟩
    right := ⟨(a.obj r).right, le_end _⟩
    left_le := fun _ hx => hx.2
    le_right := fun _ _ => le_end _ }
  map f := ⟨⟨fun _ hx => ⟨(a.map f).1.1 hx.1,hx.2⟩⟩⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private theorem dropPrefix (z : Family K n) (a : (leg i) _⦋m⦌) (c : V.{u} n)
    (h : ∀ r, Has a r c) :
    (z.maps i).app _ a = (z.maps c).app _ (after a c h) := by
  refine Eq.trans ?_ (z.prepend i c _ (before a c h) (after a c h))
  apply congrArg ((z.maps i).app _)
  apply has_ext
  intro r x
  change Has a r x ↔ (Has a r x ∧ x ≤ c) ∨ (Has a r x ∧ c ≤ x)
  rw [← and_or_left, iff_true_intro (le_total x c), and_true]

theorem agree (z : Family K n) (a : (leg i) _⦋m⦌) (b : (leg i') _⦋m⦌) (c : V.{u} n)
    (ha : Has a (first _) c) (hb : Has b (first _) c)
    (e : ∀ r x, c ≤ x → (Has a r x ↔ Has b r x)) :
    (z.maps i).app _ a = (z.maps i').app _ b := by
  rw [dropPrefix z a c (fun r => grows a (Fin.zero_le r.down) ha),
    dropPrefix z b c (fun r => grows b (Fin.zero_le r.down) hb)]
  apply congrArg ((z.maps c).app _)
  apply has_ext
  intro r x
  change Has a r x ∧ c ≤ x ↔ Has b r x ∧ c ≤ x
  exact and_congr_left (e r x)

abbrev Time (n : ℕ) := ⦋n⦌ ⟶ ⦋1⦌

def Take (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌)
    (r : V.{u} d) (x : V.{u} n) : Prop :=
  x = i ∨ (∃ y, Has b r y ∧ act (cut a) y = x) ∨
    (t.toOrderHom (act (cut b) r).down = 1 ∧ Has a (act (cut b) r) x)

theorem bounds {a : (leg i) _⦋m⦌} {t : Time m} {b : (leg j) _⦋d⦌}
    {r : V.{u} d} {x : V.{u} n} (h : Take a t b r x) :
    Has a (act (cut b) r) x := by
  rcases h with rfl | ⟨y,hy,rfl⟩ | h
  · exact (a.obj _).left
  · exact grows a (le_cut b r hy) (cut_mem a y)
  exact h.2

def switch (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌) : (leg i) _⦋d⦌ where
  obj r := {
    I := {p | p = endPt n ∨ ∃ x, Take a t b (ULift.up r) x ∧ old x = p}
    left := .inr ⟨_, .inl rfl, rfl⟩
    right := .inl rfl
    left_le := by
      rintro _ (rfl | ⟨x,h,rfl⟩)
      · exact le_end _
      exact (a.obj _).left_le _ (bounds h)
    le_right := fun _ _ => le_end _ }
  map {r s} f := by
    refine ⟨⟨?_⟩⟩
    rintro _ (h|⟨x,h,rfl⟩)
    · exact Or.inl h
    refine Or.inr ⟨x,?_,rfl⟩
    have e : ULift.up.{u} r ≤ ULift.up s := (show r ≤ s from leOfHom f)
    rcases h with h | ⟨y,hy,h⟩ | ⟨ht,h⟩
    · exact .inl h
    · exact .inr (.inl ⟨y,grows b e hy,h⟩)
    have w := (act (cut b)).monotone e
    exact .inr (.inr ⟨le_antisymm (Fin.le_last _) (ht.ge.trans (t.toOrderHom.monotone w)),grows a w h⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem has_switch (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌)
    (r : V.{u} d) (x : V.{u} n) : Has (switch a t b) r x ↔ Take a t b r x := by
  refine ⟨?_, fun h => .inr ⟨x,h,rfl⟩⟩
  rintro (h|⟨y,h,e⟩)
  · exact (old_ne x h).elim
  have : y = x := ULift.ext _ _ (Fin.castSucc_injective _ (congrArg ULift.down e))
  exact this ▸ h

theorem peak_mem (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌) (r : V.{u} d) :
    Has (switch a t b) r (act (cut a) (act (cut b) r)) :=
  (has_switch ..).mpr (.inr (.inl ⟨_,cut_mem b r,rfl⟩))

theorem cut_switch (a : (leg i) _⦋m⦌) (t : Time m) (b : (leg j) _⦋d⦌) :
    cut (switch a t b) = cut b ≫ cut a := by
  ext r : 3
  apply le_antisymm
  · exact le_cut a (act (cut b) (ULift.up r))
      (bounds ((has_switch ..).mp (cut_mem (switch a t b) (ULift.up r))))
  exact le_cut _ (ULift.up r) (peak_mem a t b (ULift.up r))

end GLCFoundations.CoherentNerve.Right.Prism
