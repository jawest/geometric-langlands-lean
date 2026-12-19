import GLCTailChartClosure
import GLCOrdComparison
open CategoryTheory CategoryTheory.Category Simplicial Opposite
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.TailChart
open CoherentNerve CoherentNerve.Cocones Assembly
open Span.Under (RightInitial)
open Cylinder (Witness)
open FilteredField
open ChartColimit
open FiniteSubcomplex
open CategoryTheory.Limits
variable {S X Y K L : SSet.{u+1}} {k : Type u} [Field k]

open FieldStages.Weights.Telescope
open PathExtension EndpointPath MonoidalCategory
variable {J : Type} {B : SSet.{1}} (d : shape (Site J) ⟶ B)
abbrev tail := onShape (ray J) ≫ d
abbrev drop : under d ⟶ under (tail d) := Cocones.restrict (onShape (ray J)) rfl

variable [SSet.Quasicategory B]
theorem covers : Covers (drop d) := Envelope.covers (closure J) rfl

theorem relative {P Q : SSet.{1}} (i : P ⟶ Q) [Mono i] :
    HasLiftingProperty i (drop d) := FieldStages.Weights.Telescope.Ordinal.right_lifting (covers d) i

theorem retract : ∃ (s : under (tail d) ⟶ under d) (H : under d ⊗ I ⟶ under d),
    s ≫ drop d = 𝟙 _ ∧ H ≫ drop d = FieldStages.Weights.Telescope.Ordinal.proj _ ≫ drop d ∧
    endpoint _ 0 ≫ H = drop d ≫ s ∧ endpoint _ 1 ≫ H = 𝟙 _ :=
  FieldStages.Weights.Telescope.Ordinal.over_base (covers d)

theorem outgoing (x y : ConeData d 0) :
    Covers (Maps.act (drop d) x y) := (covers d).right x y

theorem test (x : ConeData d 0) :
    IsColimitVertex d x ↔ IsColimitVertex (tail d) ((drop d).app _ x) :=
  Envelope.initial_iff (closure J) rfl x

omit [SSet.Quasicategory B] in
theorem mapped {E : SSet.{1}} [SSet.Quasicategory E] (q : B ⟶ E) (x : ConeData d 0) :
    IsColimitVertex (d ≫ q) (Spaces.applyCone q x) ↔
      IsColimitVertex (tail d ≫ q) (Spaces.applyCone q ((drop d).app _ x)) :=
  test (d ≫ q) _

end GLCFoundations.TailChart
