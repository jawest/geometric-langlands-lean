import GLCSumShorten
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Sums
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
variable {J : Type u} (F : J → Ch k)
open ConeTrack (rightMaps rightRestrict rightIso)
open PathExtension EndpointPath
variable (T : Ch k)
variable (v : (full F) _⦋0⦌)
open Span.Under (pathFiber pairPath pathMap baseMap pairPath_base pairPath_run)

abbrev q := compare F (targetAt F v)
abbrev endpointFiber := pathFiber (q F v) (legs F v)
abbrev apexMap := Span.Under.baseMap (q F v) (legs F v)
abbrev follow := projection F v ≫ q F v

theorem prescribed : chosen F v ≫ follow F v = Span.Under.fixed (legs F v) _ := by
  let g := chosen F v ≫ follow F v
  have z : g.app (op ⦋0⦌) PUnit.unit = legs F v :=
    (congrArg ((q F v).app _) (chosen_projection F v)).trans (joined F v)
  apply NatTrans.ext
  funext t x
  refine (congrFun (g.naturality (down t.unop.len).op) PUnit.unit).trans ?_
  exact congrArg ((tuple F (targetAt F v)).map _) z

abbrev movie := track F v ≫ follow F v

theorem movie_start : endpoint _ 0 ≫ movie F v = Span.Under.fixed (legs F v) _ := by
  rw [movie,← Category.assoc,track_start,Category.assoc,prescribed]
  rfl

theorem movie_end : endpoint _ 1 ≫ movie F v = projection F v ≫ q F v := by
  rw [movie,← Category.assoc,track_end,Category.id_comp]

/-- Use the actual apex projection. Its restrictions trace a path from
the prescribed family of edges to the restrictions of the apex map. -/
def comparison : actual F v ⟶ endpointFiber F v :=
  pairPath _ _ (projection F v) (movie F v) (movie_start F v) (movie_end F v)

theorem comparison_projection : comparison F v ≫ apexMap F v = projection F v :=
  pairPath_base _ _ _ _ _ _

theorem comparison_path :
    run (comparison F v ≫ pathMap (q F v) (legs F v)) = movie F v :=
  pairPath_run _ _ _ _ _ _

abbrev inverse := ChosenFiniteProducts.toUnit (endpointFiber F v) ≫ chosen F v
abbrev compress := Shorten.contract (rightIsoProduct F (targetAt F v)) (legs F v)

theorem reverse_path : run ((inverse F v ≫ comparison F v) ≫ pathMap (q F v) (legs F v)) =
    Span.Under.fixed (legs F v) _ := by
  rw [Category.assoc,run_pre,comparison_path,movie,inverse,comp_whiskerRight,
    Category.assoc,← Category.assoc (chosen _ _ ▷ I),track_chosen,Category.assoc (hold _),
    prescribed]
  rfl

theorem comparison_equivalence :
    comparison F v ≫ apexMap F v = projection F v ∧
    endpoint _ 0 ≫ track F v = comparison F v ≫ inverse F v ∧
    endpoint _ 1 ≫ track F v = 𝟙 _ ∧
    endpoint _ 0 ≫ compress F v = inverse F v ≫ comparison F v ∧
    endpoint _ 1 ≫ compress F v = 𝟙 _ := by
  refine ⟨comparison_projection F v,?_,track_end F v,
    Shorten.start (rightIsoProduct F (targetAt F v)) (legs F v) _ (reverse_path F v),
    Shorten.finish _ _⟩
  rw [track_start,inverse]
  rfl

end GLCFoundations.FieldStages.Weights.Sums
