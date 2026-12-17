import GLCSumLoop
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

namespace Test
abbrev film (e : Loop) : (𝟙_ SSet.{1}) ⊗ I ⟶ tuple seq lower :=
  (λ_ I).hom ≫ SSet.yonedaEquiv.symm (tuplePath e)

theorem film_endpoint (e : Loop) (i : Fin 2) :
    endpoint _ i ≫ film e = Span.Under.fixed (legs seq vertex) _ := by
  apply NatTrans.ext
  funext t x
  have h : (Span.clock.{1} t i).down = down t.unop.len ≫ SimplexCategory.δ (1-i) := by
    change (_ : t.unop ⟶ ⦋1⦌) = _
    ext j : 3
    fin_cases i <;> rfl
  change (tuple seq lower).map (Span.clock t i).down.op (tuplePath e) = _
  rw [h,op_comp,FunctorToTypes.map_comp_apply]
  exact congrArg ((tuple seq lower).map _) (ends e (1-i))

def witness (e : Loop) : 𝟙_ SSet.{1} ⟶ endpointFiber seq vertex :=
  pairPath (q seq vertex) (legs seq vertex) (chosen seq vertex ≫ projection seq vertex) (film e)
    (film_endpoint e 0) ((film_endpoint e 1).trans (prescribed seq vertex).symm)

def trace (r : 𝟙_ SSet.{1} ⟶ endpointFiber seq vertex) : (tuple seq lower) _⦋1⦌ :=
  (run (r ≫ pathMap (q seq vertex) (legs seq vertex))).app (op ⦋1⦌) (PUnit.unit,ULift.up (𝟙 ⦋1⦌))

theorem trace_witness (e : Loop) : trace (witness e) = tuplePath e := by
  rw [trace,witness,pairPath_run]
  exact (SSet.yonedaEquiv (X := tuple seq lower) (n := ⦋1⦌)).apply_symm_apply (tuplePath e)

/-- The same nonzero normalized degree-one class occurs on every
summand. Both endpoints are the prescribed family of zero arrows. -/
theorem infinite :
    IsColimitVertex (diagram seq) (canonical seq) ∧
    ∃ (r : 𝟙_ SSet.{1} ⟶ endpointFiber seq vertex) (e : Loop),
      Moore.edgeClass moduleQ e = normalizedFieldMappingClass ℚ ∧
      (∀ i, (tuple seq lower).δ i (trace r) = legs seq vertex) ∧
      ∀ j, trace r j = pathAt e ∧ ¬ ∃ z, K.σ 0 z = trace r j := by
  obtain ⟨e,h,_⟩ := fieldMapping_exists_nonboundary_edge ℚ
  refine ⟨colimit seq,witness e,e,h,?_,?_⟩
  · rw [trace_witness];exact ends e
  rw [trace_witness]
  exact fun _ => ⟨rfl,moving e h⟩
end Test

end GLCFoundations.FieldStages.Weights.Sums
