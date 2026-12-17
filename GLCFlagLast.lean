import GLCFlagTransfer
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
variable {p q m n : ℕ} {t s : SimplexCategoryᵒᵖ}
variable {i i' : V.{u} p} {j j' : V.{u} n}

variable {J : Type u} {D : Finset J ⥤ Kan.{u}} {X Y Z : Kan.{u}}
variable {a : nerve.{u} _⦋n⦌} {b : nerve.{u} _⦋m⦌}
variable {P Q : SSet.{u}} {d : ComposableArrows (Finset J) p}

theorem surj_old (v : (link (old j)).obj t) :
    ∃ w : (link j).obj t, Bridge.Cell.pushed (Right.initial n) w = v := by
  have h (i : V.{u} (n+1)) : act (Span.shift (Right.initial n)) i = old i := by
    obtain rfl|⟨i,rfl⟩ := Span.split i <;> rfl
  refine Sweep.lift_path (x := first (n+1)) (y := bump j)
    (act (Span.shift (Right.initial n))) ?_ v ?_
  · intro a b e
    rw [h,h] at e
    exact e
  intro z _ e
  obtain ⟨i,rfl⟩|rfl := casesPt z
  · exact ⟨_,(h i).symm⟩
  rw [h] at e
  exact (old_ne _ (le_antisymm (le_end _) e)).elim

theorem old_flat (w : Entry D (n+1)) (h : Flat (restrictEntry (Right.initial n) w).2)
    (i : V.{u} n) : (w.2.atVertex (old i)).Flat := by
  intro p d j t u u' v
  obtain ⟨v,rfl⟩ := surj_old v
  have e := h i d u u' v
  rw [restrict_run,restrict_run] at e
  exact e

theorem last_ext {a : nerve.{u} _⦋n+1⦌} (w z : Grid D a)
    (e : ∀ {p} (d : Word J p) {i : V.{u} p} {j : V.{u} n} {t}
        (u : (Right.leg i).obj t) (v : (link j).obj t),
        ((w.atVertex (old j)).run d i).app t (u,Bridge.Cell.pushed (Right.initial n) v) =
        ((z.atVertex (old j)).run d i).app t (u,Bridge.Cell.pushed (Right.initial n) v))
    (l : w.atVertex (endPt n) = z.atVertex (endPt n)) : w = z := by
  apply Grid.ext
  funext j
  obtain ⟨j,rfl⟩|rfl := casesPt j
  · apply Tracks.ext
    funext p d i
    apply NatTrans.ext
    funext t b
    obtain ⟨u,v⟩ := b
    obtain ⟨v,rfl⟩ := surj_old v
    exact e d u v
  exact l

theorem reindex_flat (g : ⦋m⦌ ⟶ ⦋n⦌) (w : Entry D n) (h : Flat w.2) :
    Flat (restrictEntry g w).2 := by
  intro i p d j t u u' v
  rw [restrict_run,restrict_run]
  exact h _ _ _ _ _

end GLCFoundations.Spaces.Subsets
