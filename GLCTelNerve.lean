import GLCTelLeg
import Mathlib.CategoryTheory.Functor.OfSequence
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u v
namespace GLCFoundations.FieldStages.Weights.Telescope
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right
open Cocones SimplicialModule
open CoherentNerve.Span
variable {k : Type u} [Field k] {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Ch k} {i j : V.{u} n} {a : (ambient k) _⦋n⦌}
open MappingFiber
open Sums
open PathExtension EndpointPath
open scoped ZeroObject
variable {F : ℕ → Ch k} {f : ∀ j, F j ⟶ F (j+1)}
open CochainComplex HomologicalComplex
variable (f)

abbrev naturals := SSet.uliftFunctor.{u}.obj (nerve ℕ)
def string (b : Segment.{u} n) : ComposableArrows ℕ n where
  obj := b.atIndex
  map g := homOfLE (Nat.add_le_add_left (b.flag.toOrderHom.monotone (leOfHom g)) _)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def inclusion : spine.{u} ⟶ naturals.{u} where
  app _ b := ULift.up (string b)
  naturality _ _ θ := by
    funext b
    apply ULift.ext
    apply ComposableArrows.ext _ (fun _ _ => Subsingleton.elim _ _)
    exact Segment.at_cut (arr θ.unop) b

instance inclusion_mono : Mono inclusion.{u} := by
  apply (NatTrans.mono_iff_mono_app _).mpr
  intro t
  apply (mono_iff_injective _).mpr
  intro b c e
  apply Segment.determine
  intro i
  exact congrArg (fun v : naturals.{u}.obj t => v.down.obj i) e

/-- All composites, as a strict diagram on the full ordinal nerve. -/
def extended : naturals ⟶ ambient k where
  app _ a := strict (a.down ⋙ Functor.ofSequence f)
  naturality := by
    intro s t θ
    funext a
    refine EnrichedFunctor.ext _ (fun _ => rfl) (fun i j => ?_)
    rw [eqToHom_refl,Category.comp_id]
    rfl

theorem restriction : inclusion ≫ extended f = sequence f := by
  apply spine_ext
  intro j
  rw [sequence_gen]
  apply congrArg (@strict _ _ _ 1)
  refine ComposableArrows.ext₁ rfl rfl ?_
  rw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id]
  exact Functor.ofSequence_map_homOfLE_succ f j

theorem spine_colimit :
    IsColimitVertex (sequence f) (cocone f) ∧
    (cocone f).tip = point (telescope f) ∧
    ∀ j, (ambient k).δ 2 (triangleAt f j) = edge (f j) ∧
      (ambient k).δ 0 (triangleAt f j) = edge (legMap f (j+1)) ∧
      (ambient k).δ 1 (triangleAt f j) = edge (legMap f j) ∧
      actualTrack f j =
        minus ((eHomEquiv SSet (legMap f j)).app (op ⦋1⦌) PUnit.unit)
          ((pre (inc F j) _).app (op ⦋1⦌) (ConeTrack.conePath k (diff f))) :=
  ⟨colimit f,rfl,fun j => ⟨(triangle_faces f j).1,(triangle_faces f j).2.1,
    (triangle_faces f j).2.2,track_formula f j⟩⟩

end GLCFoundations.FieldStages.Weights.Telescope
