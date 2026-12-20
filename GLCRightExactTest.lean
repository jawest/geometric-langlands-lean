import GLCRightExactBridge
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.RightExact
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Right CoherentNerve.Corner
open FilteredField
open FilteredField.SpaceBridge (Cell smallProduct factor eventual)
variable {J : Type u} [SmallCategory J] {S P : SSet.{u}} {F : J ⥤ SSet.{u}} {c : Cocone F}
variable {m n : ℕ} {i j : V.{u} n}
variable {k : Type u} [Field k] {A X Y : Ch k} {D : J ⥤ Ch k}


open Spaces.Straight ConeTrack
namespace Rational
open SignedSpan.Rational (line)
open FieldStages.Rational (U T)
open FieldStages.Mapping (inc)
open FieldStages.Mapping.Rational (large unitEdge positive finite_line)

/-- All right simplices lift for the one-term source, including this
nondegenerate 1-simplex. -/
theorem small :
    (∃ s, ∃ y : ((rights line).obj ((FieldStages.stages U).obj s)) _⦋1⦌,
      ((rights line).map (inc U s)).app _ y = insert unitEdge) ∧
    ¬ ∃ z, ((rights line).obj (FieldStages.model U)).σ 0 z = insert unitEdge := by
  constructor
  · letI := FieldStages.filtered (FieldStages.vectors U)
    have h := strictRight (FieldStages.strictColimit U) finite_line
    exact Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌)) h) (insert unitEdge)
  rintro ⟨z,e⟩
  apply positive.2
  refine ⟨extract z,?_⟩
  have w := congrArg ULift.down (congrFun ((fromRight ℚ line (FieldStages.model U)).naturality
    (SimplexCategory.σ (0 : Fin 1)).op) z)
  exact w.symm.trans ((congrArg extract e).trans (extract_insert _))

abbrev missed := insert (cochainEdge ℚ T (FieldStages.model U) large)

/-- The source cone is contractible but has infinitely many nonzero terms. -/
theorem infinite :
    PerfectNerve.Good T ∧
    EquivMap (comparison T (FieldStages.stages U)) ∧
    ¬ ∃ s, ∃ y : ((rights T).obj ((FieldStages.stages U).obj s)) _⦋1⦌,
      ((rights T).map (inc U s)).app _ y = missed := by
  letI := FieldStages.filtered (FieldStages.vectors U)
  obtain ⟨a,h⟩ := FieldStages.Mapping.Rational.strict_failure
  refine ⟨a,perfect _ _ a,?_⟩
  rintro ⟨s,y,e⟩
  exact h ⟨s,extract y,(extract_map _ y).symm.trans ((congrArg extract e).trans (extract_insert _))⟩

theorem separation : ¬ PreservesColimit (FieldStages.stages U) (rights T) := by
  intro h
  have q := isColimitOfPreserves (rights T) (FieldStages.strictColimit U)
  exact infinite.2.2 (Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌)) q) missed)

theorem unbounded : ¬ EquivMap (comparison U (FiniteSubcomplex.diagram U)) :=
  fun h => PerfectNerve.Rational.unbounded.1 (detect_perfect h)

open LiftWindow.Signed
/-- Opposite disk coordinates defeat every strict natural reverse
comparison. The filtered comparison itself needs no choice of lifts. -/
theorem signed :
    readSign v = 1 ∧ readSign (-v) = -1 ∧
    (∀ a : LiftWindow.graded thick ⟶ thick, ¬ QuasiIso (a.app LiftWindow.Signed.point)) ∧
    Nonempty (IsColimit (target line thick)) ∧ EquivMap (comparison line thick) := by
  have a := boundedFiniteFieldCohomology line finite_line
  exact ⟨signs.1,signs.2,obstructed,⟨strictRight (colimit.isColimit thick) finite_line⟩,
    perfect _ _ a⟩

end Rational

end GLCFoundations.RightExact
