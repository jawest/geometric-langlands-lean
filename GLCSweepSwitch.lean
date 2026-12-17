import GLCSweepAgree

/-! # Two-cut prism. At time zero retain the complete path.
At time one use just the two cuts at each selected index. -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {p q n m l r : ℕ} {i i' : V.{u} p} {j j' : V.{u} n}
  {x y : V.{u} m} {t s : SimplexCategoryᵒᵖ}
open Right.Prism

abbrev lo (a : Cross i j) := L n (cuts a).1
abbrev hi (a : Cross i j) := R p (cuts a).2
abbrev atCut (a : Cross i j) (z : V.{u} (n+p+1)) := lo a = z ∨ hi a = z

variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

theorem grows_cut {w v : V.{u} m} (e : w ≤ v) :
    lo (a.obj w.down) ≤ lo (a.obj v.down) ∧ hi (a.obj v.down) ≤ hi (a.obj w.down) := by
  have h := a.map (homOfLE (show w.down ≤ v.down from e))
  exact ⟨L_le.mpr ((cuts_spec _).2.2.1 _ (h.1.1 (cuts_spec _).1)),
    R_le.mpr ((cuts_spec _).2.2.2 _ (h.1.1 (cuts_spec _).2.1))⟩

abbrev index (b : (Right.leg x) _⦋l⦌) (s : V.{u} l) := (act (cut b) s).down

def Keep (s : V.{u} l) (z : V.{u} (n+p+1)) :=
  z = L n i ∨ z = R p j ∨ (∃ w, Has b s w ∧ atCut (a.obj w.down) z) ∨
    (τ.toOrderHom (cuts (a.obj (index b s))).2.down = 0 ∧ z ∈ (a.obj (index b s)).I)

theorem inside {s : V.{u} l} {z : V.{u} (n+p+1)} (h : Keep a τ b s z) :
    z ∈ (a.obj (index b s)).I := by
  rcases h with rfl|rfl|⟨w,hw,rfl|rfl⟩|h
  · exact (a.obj _).left
  · exact (a.obj _).right
  · exact (a.map (homOfLE (show w.down ≤ index b s from le_cut b s hw))).1.1 (cuts_spec _).1
  · exact (a.map (homOfLE (show w.down ≤ index b s from le_cut b s hw))).1.1 (cuts_spec _).2.1
  exact h.2

def sweep : (cross i j) _⦋l⦌ where
  obj r := {
    I := {z | Keep a τ b (ULift.up r) z}
    left := .inl rfl
    right := .inr (.inl rfl)
    left_le := fun z h => (a.obj _).left_le _ (inside a τ b h)
    le_right := fun z h => (a.obj _).le_right _ (inside a τ b h) }
  map {r s} f := by
    refine ⟨⟨?_⟩⟩
    intro z h
    rcases h with h|h|⟨w,hw,e⟩|⟨e,h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨w,(b.map f).1.1 hw,e⟩))
    have g : act (cut b) (ULift.up.{u} r) ≤ act (cut b) (ULift.up s) :=
      (act (cut b)).monotone (show r ≤ s from leOfHom f)
    exact .inr (.inr (.inr ⟨le_antisymm ((τ.toOrderHom.monotone
      (R_le.mp (grows_cut a g).2)).trans e.le) (Fin.zero_le _),
      (a.map (homOfLE (show index b (ULift.up r) ≤ index b (ULift.up s) from g))).1.1 h⟩))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem keep_iff (s : V.{u} l) (z : V.{u} (n+p+1)) :
    z ∈ ((sweep a τ b).obj s.down).I ↔ Keep a τ b s z := Iff.rfl

theorem sweep_cuts (s : V.{u} l) :
    cuts ((sweep a τ b).obj s.down) = cuts (a.obj (index b s)) := by
  have e := cuts_spec ((sweep a τ b).obj s.down)
  have f := cuts_spec (a.obj (index b s))
  exact Prod.ext (le_antisymm (f.2.2.1 _ (inside a τ b (s := s) e.1))
    (e.2.2.1 _ (.inr (.inr (.inl ⟨_,cut_mem b s,.inl rfl⟩)))))
    (le_antisymm (e.2.2.2 _ (.inr (.inr (.inl ⟨_,cut_mem b s,.inr rfl⟩))))
      (f.2.2.2 _ (inside a τ b (s := s) e.2.1)))

theorem sweep_zero : sweep a (SimplexCategory.const _ _ 0) b = (cross i j).map (cut b).op a := by
  apply flags_ext
  intro r
  ext z
  exact ⟨inside a _ b (s := ULift.up r),fun h => .inr (.inr (.inr ⟨rfl,h⟩))⟩

end GLCFoundations.FieldStages.Weights.Sweep
