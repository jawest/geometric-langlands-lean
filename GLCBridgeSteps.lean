import GLCBridgeVary
open CategoryTheory CategoryTheory.Limits Simplicial Opposite SimplicialCategory MonoidalCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.Spaces.Bridge
open scoped Classical
open CoherentNerve CoherentNerve.Corner CoherentNerve.Right Cocones
open FieldStages.Weights (relabel)
open CoherentNerve.Span
open FieldStages.Weights.Sums (link casesHead)
open FieldStages.Weights.Telescope (spine generator meeting assemble assemble_gen spine_ext back_one both_left both_right upPath start finish)
open EndpointPath (I)
variable {n m : ℕ} {s t : SimplexCategoryᵒᵖ}
variable {X Y Z : Kan.{u}} {i j : V.{u} n} {a : nerve.{u} _⦋n⦌}
open FieldStages.Weights
open FieldStages.Weights.Telescope
open Straight (original imageTracks)
open SimplicialModule
variable {k : Type u} [Field k] (A : Ch k) (D : naturals ⟶ ambient k)
abbrev stages (i : ℕ) := (fromSource A).obj (Coherent.obj D i)
def steps (i : ℕ) : stages A D i ⟶ stages A D (i+1) :=
  Straight.step (original (Coherent.stepMap D) A) i

theorem step_eq (i) : steps A D i = Spaces.post A (Coherent.stepMap D i) :=
  Straight.step_value (Coherent.stepMap D) A i

theorem spine_diagram : inclusion ≫ Spaces.diagram A D = Bridge.sequence (steps A D) := by
  apply spine_ext
  intro l
  rw [Bridge.sequence_gen,step_eq,NatTrans.comp_app,types_comp_apply,← Ordinal.adjacent_index]
  exact diagram_arrow A D _

abbrev root : Data (steps A D) 0 :=
  (Cocones.restrict inclusion (spine_diagram A D)).app _ (Spaces.cocone A D)

theorem root_apex : Bridge.apex (root A D) = (fromSource A).obj (Coherent.apex D) :=
  congrArg (fun w => w.obj (pt (first 0))) (Spaces.tip A D)

end GLCFoundations.Spaces.Bridge
