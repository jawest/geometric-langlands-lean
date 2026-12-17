import GLCApexLiftMovie

/-! # The apex-preserving map and the coherent colimit criterion -/
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Transport
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule

variable {k : Type u} [Field k] (T X : Ch k) {m n p q : ℕ} {t s : SimplexCategoryᵒᵖ}
open Cocones.Assembly PathExtension EndpointPath
open Span.Under (Malcev pathFiber pairPath pathMap baseMap pairPath_base pairPath_run path_ext)
open ConeTrack (rightIso rightDeformation intoRight fromRight intoRight_fromRight)

variable (v : (fiber T X) _⦋0⦌)

/-- Comparison with the endpoint pullback for the actual right mapping space.
The movie is chosen using relative lifting. Its projection is the actual apex simplex. -/
def comparison : actual T X v ⟶ pathsAt T X v :=
  pairPath (outMap T X) v (projection T X v) (movie T X v) (movie_left T X v) (movie_right T X v)

theorem comparison_base : comparison T X v ≫ top T X v = projection T X v :=
  pairPath_base _ _ _ _ _ _

theorem comparison_path : run (comparison T X v ≫ pathMap (outMap T X) v) = movie T X v :=
  pairPath_run _ _ _ _ _ _

theorem comparison_center : atCenter T X v ≫ comparison T X v = route T X v := by
  apply path_ext
  · change _ ≫ top T X v = _
    rw [Category.assoc,comparison_base,based]
  rw [Category.assoc,run_pre,comparison_path]
  apply NatTrans.ext
  funext t x
  exact (addition T X).left ((rootTrack T X v).app t x) ((startPath T X v).app t x)

/-- The forward map lies over the projection. The inverse is a chosen center.
The two homotopies are ordinary simplicial homotopies. -/
theorem comparison_equivalence :
    comparison T X v ≫ top T X v = projection T X v ∧
    endpoint _ 0 ≫ track T X v = comparison T X v ≫ back T X v ∧
    endpoint _ 1 ≫ track T X v = 𝟙 _ ∧
    ∃ G : pathsAt T X v ⊗ I ⟶ pathsAt T X v,
      endpoint _ 0 ≫ G = back T X v ≫ comparison T X v ∧ endpoint _ 1 ≫ G = 𝟙 _ := by
  refine ⟨comparison_base T X v,(timed T X v).choose_spec.1,(timed T X v).choose_spec.2,
    (paths_pointed T X v).choose_spec.choose,?_,(paths_pointed T X v).choose_spec.choose_spec.2.2⟩
  rw [back,Category.assoc,comparison_center]
  exact (paths_pointed T X v).choose_spec.choose_spec.2.1

theorem coherent_colimit :
    SSet.Quasicategory (full X) ∧ IsColimitVertex (strictStages X) (canonical X).val ∧
      ∀ (T : Ch k) (v : (fiber T X) _⦋0⦌), Reflection.contracts (actual T X v) ∧
        Reflection.contracts (pathsAt T X v) :=
  ⟨quasi_full X,colimit X,fun T v => ⟨right_contractible X v.val,paths_contractible T X v⟩⟩

end GLCFoundations.FieldStages.Weights.Transport
