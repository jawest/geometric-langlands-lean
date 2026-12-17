import GLCSweepPush
/-! # Prefix compatibility in both the outer and inner flags -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sweep
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
variable {k : Type u} [Field k] (T X : Ch k) {m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {p q l r : ℕ}
variable (c : (fiber T X) _⦋n⦌) (d : StringOf X p)
  {i i' : V.{u} p} {j j' : V.{u} n}
open Right.Prism
variable {x y : V.{u} m}
variable (a : (cross i j) _⦋m⦌) (τ : Prism.Time n) (b : (Right.leg x) _⦋l⦌)

theorem shared (a b : (cross i j).obj t) (h : cuts (a.obj 0) = cuts (b.obj 0))
    (e : ∀ r z, lo (a.obj 0) < z → z < hi (a.obj 0) → (z ∈ (a.obj r).I ↔ z ∈ (b.obj r).I)) :
    read T X c d a = read T X c d b := by
  have l := cuts_spec (b.obj 0)
  rw [← h] at l
  exact agree T X c d a b (cuts_spec _).1 (cuts_spec _).2.1 l.1 l.2.1 e

theorem inner (w : (paths (old y) (old x)) _⦋l⦌) :
    read T X c d (sweep a τ (Right.join w b)) = read T X c d (sweep a τ b) := by
  have h : index (Right.join w b) (first _) = index b (first _) := by
    rw [index,index,cut_join]
  apply shared T X c d _ _ (by erw [sweep_cuts (s := first l),sweep_cuts (s := first l),h])
  intro r z hz gz
  erw [lo, sweep_cuts (s := first l),h] at hz
  erw [hi, sweep_cuts (s := first l),h] at gz
  rw [keep_iff (s := ULift.up r),keep_iff (s := ULift.up r)]
  simp only [Keep,index,cut_join]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨v,hv,e⟩
    rcases hv with hv|hv
    · have t : v ≤ x := (w.obj r).le_right _ hv
      have k := grows_cut a (t.trans (le_cut b (first l) (b.obj _).left))
      rcases e with rfl|rfl
      · exact (not_lt_of_ge k.1 hz).elim
      exact (not_lt_of_ge k.2 gz).elim
    exact ⟨v,hv,e⟩
  rintro ⟨v,hv,e⟩
  exact ⟨v,.inr hv,e⟩

theorem outerL (w : (paths (L n i') (L n i)) _⦋m⦌) :
    read T X c d (sweep (Right.join w a) τ b) =
      read T X c d (Right.join ((paths _ _).map (cut b).op w) (sweep a τ b)) := by
  have eq (v) : cuts ((Right.join w a).obj v) = cuts (a.obj v) := cuts_left _ _
  apply shared T X c d _ _ (by
    change _ = cuts (w.obj (index b (first l)) ≫ (sweep a τ b).obj 0)
    rw [cuts_left,sweep_cuts (s := first l),sweep_cuts (s := first l),eq])
  intro r z hz _
  rw [lo,sweep_cuts (s := first l),eq] at hz
  have k : L n i < z := lt_of_le_of_lt ((a.obj _).left_le _ (cuts_spec _).1) hz
  have g : L n i' < z := lt_of_le_of_lt ((w.obj 0).left_le _ (w.obj 0).right) k
  have u (v) : z ∈ ((Right.join w a).obj v).I ↔ z ∈ (a.obj v).I :=
    or_iff_right (fun h => not_lt_of_ge ((w.obj v).le_right _ h) k)
  change _ ↔ z ∈ (w.obj (index b (ULift.up r))).I ∨ z ∈ ((sweep a τ b).obj r).I
  rw [or_iff_right (fun h => not_lt_of_ge ((w.obj _).le_right _ h) k),
    keep_iff (s := ULift.up r),keep_iff (s := ULift.up r)]
  simp only [Keep,atCut,lo,hi,eq,u,g.ne',k.ne']

theorem outerR (w : (paths (R p j) (R p j')) _⦋m⦌) :
    read T X c d (sweep (Right.join a w) τ b) =
      read T X c d (Right.join (sweep a τ b) ((paths _ _).map (cut b).op w)) := by
  have eq (v) : cuts ((Right.join a w).obj v) = cuts (a.obj v) := cuts_right _ _
  apply shared T X c d _ _ (by
    change _ = cuts ((sweep a τ b).obj 0 ≫ w.obj (index b (first l)))
    rw [cuts_right,sweep_cuts (s := first l),sweep_cuts (s := first l),eq])
  intro r z _ hz
  rw [hi,sweep_cuts (s := first l),eq] at hz
  have k : z < R p j := lt_of_lt_of_le hz ((a.obj _).le_right _ (cuts_spec _).2.1)
  have g : z < R p j' := lt_of_lt_of_le k ((w.obj 0).le_right _ (w.obj 0).left)
  have u (v) : z ∈ ((Right.join a w).obj v).I ↔ z ∈ (a.obj v).I :=
    or_iff_left (fun h => not_lt_of_ge ((w.obj v).left_le _ h) k)
  change _ ↔ z ∈ ((sweep a τ b).obj r).I ∨ z ∈ (w.obj (index b (ULift.up r))).I
  rw [or_iff_left (fun h => not_lt_of_ge ((w.obj _).left_le _ h) k),
    keep_iff (s := ULift.up r),keep_iff (s := ULift.up r)]
  simp only [Keep,atCut,lo,hi,eq,u,g.ne,k.ne]

end GLCFoundations.FieldStages.Weights.Sweep
