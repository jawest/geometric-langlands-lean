import GLCDirectInitial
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

namespace Rational
open FiniteSupport.Rational (copies inAt outAt moving whole support_iff nondegenerate)
open SignedSpan.Rational (line)
open FieldStages.Mapping.Rational (unitEdge)

theorem factors (j : Set ℕ) (a : Finset (Set ℕ)) :
    (∃ f : copies j ⟶ (sums copies).obj a, f ≫ inc copies a = inAt j) ↔ j ∈ a := by
  constructor
  · rintro ⟨f,h⟩
    apply (support_iff j a).mp
    refine ⟨((FiniteSupport.functor line).map f).app (op ⦋1⦌) unitEdge,?_⟩
    change ((FiniteSupport.functor line).map f ≫ (FiniteSupport.functor line).map
      (inc copies a)).app (op ⦋1⦌) unitEdge = _
    rw [← Functor.map_comp,h]
  intro h
  exact ⟨FieldStages.leg copies a ⟨j,h⟩,
    FieldStages.include_leg (FiniteSupport.sumFan copies) a ⟨j,h⟩⟩

abbrev singletonLeg (j : Set ℕ) := FieldStages.leg copies {j} ⟨j,Finset.mem_singleton_self j⟩

/-- In the very cocone certified initial, the singleton stage recovers the
discrete coproduct leg at j. Projection at j annihilates every proposed
stage of the countable sequence, yet detects the original injection. -/
theorem regression (c : ℕ → Finset (Set ℕ)) :
    IsColimitVertex (FiniteSupport.strictDiagram copies) (FiniteSupport.cone copies) ∧
    (¬ ∀ a : Finset (Set ℕ), ∃ n, a ≤ c n) ∧
    ∃ j : Set ℕ,
      (FiniteSupport.cone copies).cells.app _ (FiniteSupport.vertex {j}) = edge (inc copies {j}) ∧
      edge (singletonLeg j ≫ inc copies {j}) = (Sums.piece copies (Sums.canonical copies) j).val ∧
      singletonLeg j ≫ inc copies {j} = inAt j ∧
      inAt j ≫ outAt j = 𝟙 (copies j) ∧
      (¬ ∃ x, whole.σ 0 x = moving j) ∧
      ∀ n, inc copies (c n) ≫ outAt j = 0 ∧
        ¬ ∃ f : copies j ⟶ (sums copies).obj (c n), f ≫ inc copies (c n) = inAt j := by
  obtain ⟨j,h⟩ := FiniteSupport.diagonal c
  exact ⟨colimit copies,FiniteSupport.no_countable_cofinal c,j,(legs copies {j}).1,
    (legs copies {j}).2 ⟨j,Finset.mem_singleton_self _⟩,
    FieldStages.include_leg (FiniteSupport.sumFan copies) {j} ⟨j,Finset.mem_singleton_self _⟩,
    (FiniteSupport.Rational.select j j).trans (if_pos rfl),nondegenerate j,
    fun n => ⟨FiniteSupport.Rational.omit_label (c n) j (h n),fun e => h n ((factors j _).mp e)⟩⟩

end Rational

end GLCFoundations.FieldStages.Weights.Direct
