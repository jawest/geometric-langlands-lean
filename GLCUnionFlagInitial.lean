import GLCUnionFlagCanonical
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Subsets
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights
open FieldStages.Weights.Sums (link)
open CoherentNerve.Span (bump shift)
open FieldStages.Weights.Telescope (upPath)
open CoherentNerve.Span (clock)
open EndpointPath (I)
open PathExtension (endpoint)
namespace Resolution

variable {J : Type u} {k : Type u} [Field k] {F : J → Ch k} {A : Ch k}
variable {n m : ℕ} {t r : SimplexCategoryᵒᵖ} {i j : V.{u} n}
variable {X : SSet.{u}} {Y Z W : Kan.{u}}
open Bridge (atPt Cell onTail tail_pad bumped peak peak_unit Port frontPt zero drop single)
open CoherentNerve.Span (same_val direct)
variable {b d : Data (stages F A) 0}

open CoherentNerve.Span (stem_unique stem bit)
open FieldStages.Weights.Telescope (start finish)
open Bridge (ins ins_start ins_finish ins_join ins_push erase erase_ins recover bit_ins separate)

open CoherentNerve.Span.Under (pathFiber baseMap pathMap pairPath pairPath_base pairPath_run path_ext)
open EndpointPath (run run_pre run_eval)
open Bridge (Chart)
variable {P Q : SSet.{u}}

variable (F A)

/-- No support condition on the target vertex or its tracks. -/
theorem fiber_contract (d : Data (stages F A) 0) :
    Reflection.contracts (Fiber (origin F A) d) := by
  letI := locally_kan (apex (origin F A)) (apex d)
  letI := (apex d).kan
  letI := internal_kan (bar F A) (apex d).val
  apply Bridge.Factor.contracts
  rw [post_eq]
  exact equiv F A (apex d).val

theorem union_colimit :
    IsColimitVertex (diagram (stages F A)) (canonical F A).val := by
  rw [original]
  letI := Spaces.quasicategory.{u}
  letI := Assembly.under_quasi (diagram (stages F A))
  exact Transport.initial_of_left (fun d => shrinks (fiber_contract F A d))

theorem unrestricted (z : Data (stages F A) 0) :
    Reflection.contracts (Flags (canonical F A).val z) :=
  (union_criterion F A).mp (union_colimit F A) z

theorem perfect (h : PerfectNerve.Good A) :
    IsColimitVertex (FiniteSupport.imageDiagram F A) (FiniteSupport.imageCone F A) :=
  full_of_flags F A h (unrestricted F A)

end Resolution
end GLCFoundations.Spaces.Subsets
