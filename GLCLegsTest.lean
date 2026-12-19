import GLCLegsExample
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits Simplicial Opposite MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Legs
open scoped Classical
open CoherentNerve CoherentNerve.Cocones
open CoherentNerve.Span (clock)
open SpaceBridge (Out)
open Overlap (Chart view seen cut)
open Matching (shrink)
open Assembly (Covers)
open FieldStages.Weights.Telescope.Ordinal (right_lifting)
open EndpointPath (I hold)
variable {X Y Z S K P : SSet.{u+1}} {n : ℕ} {t s : SimplexCategoryᵒᵖ}

/-- Even allowing the new apex to be freely chosen cannot help.
The old value forces its apex on every parameter simplex. -/
theorem free {d : I ⟶ S} {b : ConeData d 0}
    (v : (Out (seen origin b) (seen origin b)) _⦋0⦌)
    (h : ∀ w : Chart (rim b) (tips b v), last ∉ w.dom.obj _) :
    ¬∃ H : two ⟶ Out (seen whole b) (seen whole b),
      fixedSide.ι ≫ H = rim b ≫ cut whole b b ∧
      H ≫ shrink b b (show origin ≤ whole from le_top) = prescribe b v := by
  rintro ⟨H,e,r⟩
  let w : Chart (rim b) (tips b v) := {
    dom := whole
    val := H
    rel := e
    tipEq := fun t x => congrArg (fun z : (Out (seen origin b) (seen origin b)).obj t =>
      z.val.tip) (congrFun (NatTrans.congr_app r t) x) }
  exact h w trivial

namespace Rational
open scoped FieldStages.Weights
open FieldStages.Weights.Telescope.Idem
open FieldStages.Weights.Telescope.Idem.Rational (cube projection idempotent)
open HomologicalComplex
attribute [local instance] Spaces.quasicategory

abbrev b := cone (edge projection) (Spaces.toSpaces cube)

theorem kept : (homologyMap projection 0).hom Test.kept ≠ 0 := by
  change (homologyMap (Test.P.map e) 0).hom Test.kept ≠ 0
  rw [Test.effect]
  exact (show Test.kept ≠ 0 from Test.nonzero 0 one_ne_zero)

/-- Both cocones are colimits, the source is perfect, and the parameter
boundary has a global extension. The old prescription nevertheless fails
to extend across the single new leg. -/
theorem counterexample :
    PerfectNerve.Good cube ∧
    IsColimitVertex (D (edge projection)) (lastCone (D (edge projection))) ∧
    IsColimitVertex (D (edge projection) ≫ Spaces.toSpaces cube) b ∧
    (homologyMap projection 0).hom Test.kept ≠ 0 ∧
    (∃ H : two ⟶ Out b b, fixedSide.ι ≫ H = rim b) ∧
    ∃ v : (Out (seen origin b) (seen origin b)) _⦋0⦌,
      v.val.tip = (Spaces.toSpaces cube).app _ (edge projection) ∧
      ¬Pass (chart b v) stable ∧
      ¬∃ H : two ⟶ Out (seen whole b) (seen whole b),
        fixedSide.ι ≫ H = rim b ≫ cut whole b b ∧
        H ≫ shrink b b (show origin ≤ whole from le_top) = prescribe b v := by
  letI : SSet.Quasicategory (FieldStages.Weights.ambient ℚ) := mappingNerve_quasicategory (A:=ModuleCat.{0} ℚ) ℚ
  obtain ⟨v,j,h,k⟩ := obstruction projection idempotent lost
  exact ⟨Projector.Example.cube_good,simplex_colimit (S:=FieldStages.Weights.ambient ℚ) (D (edge projection)),Legs.colimit _ _,kept,
    ⟨Assembly.constant two (good b),rfl⟩,v,j,k,free v h⟩

end Rational

end GLCFoundations.FilteredField.Legs
