import GLCDirectShrink
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FieldStages.Weights.Direct
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones SimplicialModule
open Sums (link)
open CoherentNerve.Span (bump shift)
open Telescope (upPath)
open Spaces.Subsets (Word send before lo hi splice splitIso splice_pre splice_post splice_map splice_sides sides_splice sides)
variable {k : Type u} [Field k]

open Sums (atPt Cell Port onTail tail_pad bumped)
open CoherentNerve.Span (same_val direct clock stem_unique stem bit)
open EndpointPath (I)
open Telescope (start)
open Spaces.Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate frontPt zero drop single)
variable {J : Type u} {D : Finset J ⥤ Ch k} {F : J → Ch k}
variable {n m p q : ℕ} {t r : SimplexCategoryᵒᵖ}
variable {i j : V.{u} n} {l l' : V.{u} p} {s : Word J p}
variable {X Y Z : Ch k} {P Q : SSet.{u}}
variable {b d : Data D 0}

open scoped ZeroObject
open Sums (inj merge merge_pre)
open Spaces.Subsets.Resolution (bar Token Rel gen_surj tok_eq climb)
open Spaces (maps)
open scoped Spaces
open MonoidalClosed (curry uncurry uncurry_eq uncurry_natural_left uncurry_curry uncurry_injective)
open Spaces.Subsets.Resolution (ev_curry nat)
open FiniteSupport (inc)

variable {z : Data (sums F) 0}
open PathExtension (endpoint)
open CoherentNerve.Span.Under (pathFiber pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Spaces.Bridge (Chart)

variable (F)

/-- Initiality in the full cocone quasicategory of the field-complex nerve. -/
theorem colimit : IsColimitVertex (FiniteSupport.strictDiagram F) (FiniteSupport.cone F) := by
  letI : SSet.Quasicategory (ambient k) := mappingNerve_quasicategory k
  letI := Assembly.under_quasi (FiniteSupport.strictDiagram F)
  exact Transport.initial_of_left (fun z => shrinks (F := F) z)

theorem all_targets (c : (under (FiniteSupport.strictDiagram F)) _⦋0⦌) :
    Reflection.contracts (Right.space (S := under (FiniteSupport.strictDiagram F))
      (FiniteSupport.cone F) c) := (colimit F).2 c

/-- Each finite-stage leg is the canonical map from the finite subcoproduct.
Composing with an individual injection recovers the discrete coproduct edge. -/
theorem legs (a : Finset J) :
    (FiniteSupport.cone F).cells.app _ (FiniteSupport.vertex a) = edge (inc F a) ∧
    ∀ j : a, edge (FieldStages.leg F a j ≫ inc F a) =
      (Sums.piece F (Sums.canonical F) j.val).val := by
  refine ⟨FiniteSupport.leg_edge F a,fun j => ?_⟩
  rw [Sums.canonical_leg,show FieldStages.leg F a j ≫ inc F a = inj F j.val from
    FieldStages.include_leg (FiniteSupport.sumFan F) a j]

/-- The specified diagram has the given coherent colimit, and mapping
out of any perfect source preserves this particular colimit. -/
theorem preserved (A : Ch k) (h : PerfectNerve.Good A) :
    IsColimitVertex (FiniteSupport.strictDiagram F) (FiniteSupport.cone F) ∧
    IsColimitVertex (FiniteSupport.imageDiagram F A) (FiniteSupport.imageCone F A) :=
  ⟨colimit F,Spaces.Subsets.Resolution.perfect F A h⟩

end GLCFoundations.FieldStages.Weights.Direct
