import GLCProbeLoops
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
noncomputable section
universe u
namespace GLCFoundations.FilteredField.Probe
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides)
open MonoidalCategory SpaceBridge
open CoherentNerve.Span (reverse clock)
open Cylinder (point route route_start route_end route_id advance fiber inside)
local notation "𝕀" => EndpointPath.I
open Windows (Bounds part)
open Spaces (applyCone)
variable {k : Type u} [Field k] {J : Type u} [SmallCategory J] {A : Ch k}
  {i j : J} {g : shape J ⟶ ambient k} {w : ConeData g 0}
open Wide (loops send tip inc action respects leg_exists)
open FieldStages.Weights.Telescope.Compact (push push_comp)
open Moore (edgeClass)
variable {r : Bounds J} {q : ConeData (piece g r) 0} {a : ConeData (piece g r) 1}

variable [IsFiltered J]

theorem support (hw : IsColimitVertex g w) (good : PerfectNerve.Good A)
    (V : Finset (loops A (tip w))) (start : Bounds J) :
    ∃ r₀ ≥ start, ∀ r ≥ r₀, ∀ x ∈ V, ∃ i, vertex i ∈ (part r).obj (op ⦋0⦌) ∧
      ∃ z : loops A (Wide.stage g i), Based (send A (inc w i) z) x := by
  induction V using Finset.induction_on with
  | empty => exact ⟨start,le_rfl,fun _ _ _ h => (Finset.not_mem_empty _ h).elim⟩
  | @insert v V _ ih =>
    obtain ⟨i,z,h⟩ := Wide.lift_loop hw good v
    obtain ⟨r,e⟩ := Windows.exhaust (op ⦋0⦌) (vertex i)
    obtain ⟨s,hs,u⟩ := ih
    refine ⟨r ⊔ s,hs.trans le_sup_right,?_⟩
    intro b hb x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ⟨i,Windows.increasing (le_sup_left.trans hb) _ e,z,h⟩
    exact u b (le_sup_right.trans hb) x hx

def Ready (A : Ch k) (w : ConeData g 0) (r : Bounds J)
    (V : Finset (loops A (tip w))) : Prop :=
  (∃ (q : ConeData (piece g r) 0) (a : ConeData (piece g r) 1),
    IsColimitVertex (piece g r) q ∧
    (under (piece g r)).δ 1 a = q ∧
    (under (piece g r)).δ 0 a = (restrict (part r).ι rfl).app _ w) ∧
  ∀ (q : ConeData (piece g r) 0) (a : ConeData (piece g r) 1),
    IsColimitVertex (piece g r) q →
    (under (piece g r)).δ 1 a = q →
    (under (piece g r)).δ 0 a = (restrict (part r).ι rfl).app _ w →
    Carries A w r q a V

/-- A single tail of windows works for all coherent targets, all
parameter subcomplexes, every choice of comparison from a window
colimit, and all specified based loops. -/
theorem eventual (hw : IsColimitVertex g w) (good : PerfectNerve.Good A)
    (V : Finset (loops A (tip w))) (start : Bounds J) :
    ∃ r₀ ≥ start, ∀ r ≥ r₀, Ready A w r V := by
  obtain ⟨s,j,u⟩ := support hw good V start
  refine ⟨s,j,?_⟩
  intro b hb
  obtain ⟨y,hy⟩ := exists_piece g b
  obtain ⟨e,l,t⟩ := Square.initial_edge hy ((restrict (part b).ι rfl).app _ w)
  exact ⟨⟨y,e,hy,l,t⟩,fun q a h l t =>
    on_window (g := g) (w := w) (r := b) (q := q) (a := a) A V (u b hb) h l t⟩

end GLCFoundations.FilteredField.Probe
