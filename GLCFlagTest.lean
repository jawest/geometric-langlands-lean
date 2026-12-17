import GLCFlagCriterion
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

theorem eval_arrow (f : X ⟶ Y) (x : X.val.obj t) :
    (Spaces.eval X.val Y.val).app t (x,(eHomEquiv SSet f).app t PUnit.unit) =
      (show X.val ⟶ Y.val from f).app t x :=
  congrFun (NatTrans.congr_app (MonoidalClosed.uncurry_curry
    ((ρ_ X.val).hom ≫ (show X.val ⟶ Y.val from f))) t) (x,PUnit.unit)

namespace Check
open SignedSpan.Rational (line)
open FiniteSupport.Rational (copies moving)

abbrev test := chosen copies line

/-- Read a nonconstant rational edge on the mixed cell obtained
from an actual flag in the transported cocone. -/
def run (s : Finset (Set ℕ)) (x : (FiniteSupport.atStage copies line s) _⦋1⦌) :
    FiniteSupport.Rational.whole _⦋1⦌ :=
  (Spaces.eval (FiniteSupport.atStage copies line s) FiniteSupport.Rational.whole).app (op ⦋1⦌)
    (x,(read test.val (ComposableArrows.mk₀ s) (first 0) (first 0)).app (op ⦋1⦌)
      (seed _,Span.direct _))

theorem run_eq (s : Finset (Set ℕ)) (x : (FiniteSupport.atStage copies line s) _⦋1⦌) :
    run s x = (FiniteSupport.put copies line s).app (op ⦋1⦌) x := by
  unfold run test
  have e := image_value copies line (ComposableArrows.mk₀ s) (first 0)
    (seed (op ⦋1⦌)) (Span.direct _)
  have h : (read (chosen copies line).val (ComposableArrows.mk₀ s) (first 0) (first 0)).app
      (op ⦋1⦌) (seed _,Span.direct _) =
      (eHomEquiv SSet ((total copies line).ι.app s)).app (op ⦋1⦌) PUnit.unit := by
    exact (Span.same_val (x := L 0 (first 0)) (y := R 0 (first 0))
      (congrArg (fun c => raw c (ComposableArrows.mk₀ s)) (chosen_val copies line))
      (src test.val _ _) (dst test.val _ _) (src (image copies line) _ _) (dst (image copies line) _ _)
        (splice (seed _) (Span.direct _))).trans e
  rw [h]
  exact eval_arrow ((total copies line).ι.app s) x

theorem regression (c : ℕ → Finset (Set ℕ)) :
    Span.Under.RightInitial (X := StrictCone copies line) test ∧
    ∃ j : Set ℕ, (¬ ∃ x, FiniteSupport.Rational.whole.σ 0 x = moving j) ∧
      (∃ x, run {j} x = moving j) ∧ ∀ n, ¬ ∃ x, run (c n) x = moving j := by
  simp_rw [run_eq]
  exact ⟨initial_image_strict copies line (FiniteSupport.Rational.regression c).1,
    (FiniteSupport.Rational.regression c).2⟩

end Check

end GLCFoundations.Spaces.Subsets
