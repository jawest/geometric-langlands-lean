import GLCRayConeTrack
open CategoryTheory CategoryTheory.Limits CategoryTheory.Category Simplicial Opposite MonoidalCategory
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section
universe u
namespace GLCFoundations.RayCone
open scoped Classical
open CoherentNerve CoherentNerve.Cocones Assembly Assembly.Union Tower
open FieldStages.Weights.Telescope (naturals inclusion generator)
open PathExtension EndpointPath
open Rungs (Resolution colored blank)
variable {K S U : SSet.{u+1}} {n : ℕ}

open scoped FieldStages.Weights
open FieldStages.Weights (ambient Ch)
open FieldStages.Weights.Telescope

variable {k : Type u} [Field k] (R : Resolution K) (d : K ⟶ ambient k)

def liftField : Extension R d := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  exact (extensions R d).some

def colimitCone : ConeData d 0 :=
  (liftField R d).extend.app _ (Coherent.chosen (R.ray ≫ d))

theorem initial : IsColimitVertex d (colimitCone R d) :=
  (liftField R d).universal _ (Coherent.universal _)

theorem tip : (colimitCone R d).tip = Right.point (Coherent.apex (R.ray ≫ d)) :=
  (congrFun (NatTrans.congr_app (liftField R d).tip (op ⦋0⦌))
    (Coherent.chosen (R.ray ≫ d))).trans (Coherent.tip_eq _)

theorem track : Track (d:=R.ray ≫ d) (Coherent.chosen (R.ray ≫ d))
    ((cut R d).app _ (colimitCone R d)) :=
  at_vertex (liftField R d).retract (Coherent.chosen _)

/-- The tested diagram uses exactly the original ray. The chosen
restriction has the mapped signed telescope as tip, and is joined to
its canonical cocone by an edge over the degenerate edge on that tip. -/
def Tests (x : ConeData d 0) (A : Ch k) : Prop :=
  R.ray ≫ (d ≫ Spaces.toSpaces A) = Spaces.diagram A (R.ray ≫ d) ∧
  IsColimitVertex (d ≫ Spaces.toSpaces A) (Spaces.applyCone (Spaces.toSpaces A) x) ∧
  (Spaces.applyCone (Spaces.toSpaces A) x).tip =
    Right.point ((Spaces.fromSource A).obj (Coherent.apex (R.ray ≫ d))) ∧
  IsColimitVertex (Spaces.diagram A (R.ray ≫ d))
    ((cut R (d ≫ Spaces.toSpaces A)).app _ (Spaces.applyCone (Spaces.toSpaces A) x)) ∧
  Track (d:=Spaces.diagram A (R.ray ≫ d)) (Spaces.cocone A (R.ray ≫ d))
    ((cut R (d ≫ Spaces.toSpaces A)).app _ (Spaces.applyCone (Spaces.toSpaces A) x))

theorem from_ray (A : Ch k)
    (hs : IsColimitVertex (Spaces.diagram A (R.ray ≫ d)) (Spaces.cocone A (R.ray ≫ d))) :
    Tests R d (colimitCone R d) A := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Spaces.quasicategory.{u}
  have i := (R.test d (Spaces.toSpaces A) (Coherent.universal _) (initial R d)).mpr hs
  refine ⟨rfl,i,?_,(R.initial_iff _ _).mp i,
    at_vertex ((liftField R d).tested (Spaces.toSpaces A)) (Coherent.chosen _)⟩
  have v : (colimitCone R d).tip = (Coherent.chosen (R.ray ≫ d)).tip :=
    (tip R d).trans (Coherent.tip_eq _).symm
  exact (congrArg ((Spaces.toSpaces A).app _) v).trans (Spaces.tip A _)

theorem simultaneous (k : Type u) [Field k] [SSet.Quasicategory K]
    (q : Countable (Σ n, K.nonDegenerate n))
    (h : ∀ {L : SSet.{u+1}}, Finite (Σ n, L.nonDegenerate n) → ∀ f : L ⟶ K,
      Nonempty (ConeData f 0)) :
    ∃ P : Resolution K, ∀ D : K ⟶ ambient k,
      IsColimitVertex D (colimitCone P D) ∧
      (colimitCone P D).tip = Right.point (Coherent.apex (P.ray ≫ D)) ∧
      Track (d:=P.ray ≫ D) (Coherent.chosen (P.ray ≫ D))
        ((cut P D).app _ (colimitCone P D)) ∧
      ∀ A : Ch k, PerfectNerve.Good A → Tests P D (colimitCone P D) A := by
  obtain ⟨P⟩ := Rungs.resolution (Rungs.join_iff.mpr h) q
  exact ⟨P,fun D => ⟨initial P D,tip P D,track P D,fun A good =>
    from_ray P D A (Spaces.Bridge.sequential A _ good)⟩⟩

open Spaces.Ray in
theorem with_strict {B : SSet.{1}} {F : Type} [Field F] (P : Resolution B)
    (D : B ⟶ ambient F) (A : Ch F) (good : PerfectNerve.Good A) :
    Tests P D (colimitCone P D) A ∧
    IsColimitVertex (Spaces.Ray.seq (models A (P.ray ≫ D) ⋙ Spaces.Ray.forget F))
      (full (kanCone A (P.ray ≫ D))) := by
  obtain ⟨a,b⟩ := both_initial A (P.ray ≫ D) good
  exact ⟨from_ray P D A a,b⟩

end GLCFoundations.RayCone
