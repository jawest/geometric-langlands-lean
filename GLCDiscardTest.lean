import GLCDiscardLeg
import GLCDiscardPermanent
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Discard
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Direct
open scoped ZeroObject
open CategoryTheory.Category
namespace Rational
open SignedSpan.Rational (line)
open FiniteSupport.Rational (copies inAt outAt moving whole nondegenerate)
open HomologicalComplex CochainComplex

abbrev solution := cocone disk copies
abbrev shapeMap := Direct.diagram system

theorem regression (c : ℕ → Finset Label) :
    IsColimitVertex shapeMap solution ∧
    IsColimitVertex (shapeMap ≫ Spaces.toSpaces line)
      (Spaces.applyCone (Spaces.toSpaces line) solution) ∧
    (¬ ∀ s : Finset Label, ∃ n, s ≤ c n) ∧
    ∃ j : Label,
      let f := system.map (homOfLE (Finset.empty_subset ({j} : Finset Label)))
      ¬ Mono f ∧ readQ ∅ (q ∅) = 1 ∧ q ∅ ≠ 0 ∧
      Nonempty (Homotopy (q ∅) 0) ∧ q ∅ ≫ f = 0 ∧
      solution.cells.app _ (FiniteSupport.vertex {j}) = edge (inclusion disk copies {j}) ∧
      p j ≫ inclusion disk copies {j} = inAt j ∧
      (axis j).inv ≫ homologyMap (p j) (-1) ≫ homologyMap (inclusion disk copies {j}) (-1) ≫
        homologyMap (outAt j) (-1) ≫ (axis j).hom = 𝟙 _ ∧
      (¬ ∃ x, whole.σ 0 x = moving j) ∧
      (∃ x, ((FiniteSupport.functor line).map (inclusion disk copies {j})).app (op ⦋1⦌) x = moving j) ∧
      ∀ n, ¬ ∃ x, ((FiniteSupport.functor line).map (inclusion disk copies (c n))).app
        (op ⦋1⦌) x = moving j := by
  obtain ⟨j,h⟩ := FiniteSupport.diagonal c
  obtain ⟨a,b⟩ := preserved line disk copies collapse (FiniteSupport.Rational.regression c).1
  have e : (∅ : Finset Label) < {j} := Finset.empty_ssubset_singleton
  obtain ⟨u,v,w,r⟩ := kernel e
  exact ⟨a,b,FiniteSupport.no_countable_cofinal c,j,r,coordinate _,u,v,w,legs _ _ _,p_leg j,
    survives j,nondegenerate j,(support j _).mpr (Finset.mem_singleton_self _),
    fun n l => h n ((support j _).mp l)⟩

end Rational

end GLCFoundations.FieldStages.Weights.Discard
