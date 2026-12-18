import GLCUnionFlagWitness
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
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

namespace Rational
open SignedSpan.Rational (line)
open FiniteSupport.Rational (copies moving)

abbrev paint (j : Set ℕ) : bar copies line ⟶ FiniteSupport.Rational.whole :=
  stamp j copies line ≫ SSet.yonedaEquiv.symm (moving j)

abbrev witness (j : Set ℕ) := flagTarget (Y := Subsets.whole copies line) (paint j)

abbrev input (j : Set ℕ) := (FiniteSupport.takeAt copies line ∅).app (op ⦋1⦌) (moving j)

abbrev read (j : Set ℕ) (a : (Right.leg (first.{0} 1)) _⦋1⦌) :=
  (Spaces.eval _ FiniteSupport.Rational.whole).app (op ⦋1⦌)
    (feed copies line (step j) (first 1) (input j) a,track (witness j) (op ⦋1⦌))

theorem different (j : Set ℕ) :
    read j rising = moving j ∧ ∃ x, FiniteSupport.Rational.whole.σ 0 x = read j still := by
  have a (v) : read j v = (paint j).app _ (feed copies line (step j) (first 1) (input j) v) :=
    flagValue (Y := Subsets.whole copies line) (paint j) _
  rw [a,a,paint,NatTrans.comp_app,types_comp_apply,types_comp_apply,rises,rests]
  refine ⟨SSet.yonedaEquiv.apply_symm_apply (moving j),?_⟩
  let q := SSet.yonedaEquiv.symm (moving j)
  exact ⟨q.app _ (Span.clock (op ⦋0⦌) 0),
    (congrFun (q.naturality (SimplexCategory.σ 0).op) (Span.clock (op ⦋0⦌) 0)).symm⟩

/-- Varying only the stage flag changes a degenerate edge into a
nondegenerate one. This target lies outside the strict subcomplex. -/
theorem not_flat (j : Set ℕ) : ¬ Flat (view (witness j)) := by
  intro h
  have e : read j rising = read j still :=
    flat_values (witness j) h (step j) (first 1) (input j) rising still
  obtain ⟨r,x,s⟩ := different j
  exact FiniteSupport.Rational.nondegenerate j ⟨x,s.trans (e.symm.trans r)⟩

theorem regression (c : ℕ → Finset (Set ℕ)) :
    IsColimitVertex (FiniteSupport.imageDiagram copies line) (FiniteSupport.imageCone copies line) ∧
    (¬ ∀ s : Finset (Set ℕ), ∃ n, s ≤ c n) ∧
    ∃ j, (¬ Flat (view (witness j))) ∧
      Reflection.contracts (Flags (canonical copies line).val (witness j)) ∧
      (∃ x, Check.run {j} x = read j rising) ∧
      ∀ n, ¬ ∃ x, Check.run (c n) x = read j rising := by
  obtain ⟨j,_,h,e⟩ := (Check.regression c).2
  refine ⟨perfect copies line (FiniteSupport.Rational.regression c).1,
    FiniteSupport.no_countable_cofinal c,j,not_flat j,unrestricted _ _ _,?_⟩
  rw [(different j).1]
  exact ⟨h,e⟩

end Rational

end Resolution
end GLCFoundations.Spaces.Subsets
