import GLCSweepTrim
import GLCSweepBoundary
/-! # Reading only the common central part of a mixed path -/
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

variable {u : V.{u} p} {v : V.{u} n}
theorem read_core (a : (cross i j).obj t)
    (h : L n u ∈ (a.obj 0).I) (g : R p v ∈ (a.obj 0).I)
    (f : atStage X d i ⟶ atStage X d u) :
    read T X c d a = ((BK.spaces T X).map f.op).app t (read T X c d (core a h g)) := by
  have e := read_base T X c d (pre a h) (Right.join (core a h g) (post a g)) f
  rw [factor,read_tail] at e
  exact e

theorem middle_equal (a : (cross i j).obj t) (b : (cross i' j').obj t)
    (h : L n u ∈ (a.obj 0).I) (g : R p v ∈ (a.obj 0).I)
    (h' : L n u ∈ (b.obj 0).I) (g' : R p v ∈ (b.obj 0).I)
    (e : ∀ r z, L n u < z → z < R p v → (z ∈ (a.obj r).I ↔ z ∈ (b.obj r).I)) :
    core a h g = core b h' g' := by
  apply flags_ext
  intro r
  ext z
  change (z ∈ (a.obj r).I ∧ z ∈ Set.Icc (L n u) (R p v)) ↔
    (z ∈ (b.obj r).I ∧ z ∈ Set.Icc (L n u) (R p v))
  apply and_congr_left
  rintro ⟨l,w⟩
  rcases l.eq_or_lt with rfl|l
  · exact iff_of_true (persists _ h _) (persists _ h' _)
  rcases w.eq_or_lt with rfl|w
  · exact iff_of_true (persists _ g _) (persists _ g' _)
  exact e r z l w

theorem agree (a : (cross i j).obj t) (b : (cross i j).obj t)
    (h : L n u ∈ (a.obj 0).I) (g : R p v ∈ (a.obj 0).I)
    (h' : L n u ∈ (b.obj 0).I) (g' : R p v ∈ (b.obj 0).I)
    (e : ∀ r z, L n u < z → z < R p v → (z ∈ (a.obj r).I ↔ z ∈ (b.obj r).I)) :
    read T X c d a = read T X c d b := by
  let f := arrow X d (pre a h)
  rw [read_core T X c d a h g f,read_core T X c d b h' g' f,middle_equal a b h g h' g' e]

end GLCFoundations.FieldStages.Weights.Sweep
