import GLCProbeWindow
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

/-- Any chosen comparison edge realizes the original leg up to a
chain homotopy. In particular it realizes it on based loop classes. -/
theorem compare_leg (v : vertex i ∈ (part r).obj (op ⦋0⦌))
    (s : (under (piece g r)).δ 1 a = q)
    (t : (under (piece g r)).δ 0 a = (restrict (part r).ι rfl).app _ w)
    {f : tip q ⟶ tip w} (p : a.tip = edge f) (x : loops A (Wide.stage g i)) :
    Based (send A f (send A (leg_exists q ⟨vertex i,v⟩).choose x))
      (send A (inc w i) x) := by
  let z : (part r : SSet) _⦋0⦌ := ⟨vertex i,v⟩
  obtain ⟨u,l,h⟩ := Wide.readPost (d := piece g r) (T := tip w) z s t p
  have e : inc w i = u := edge_injective ((leg_exists w (vertex i)).choose_spec.symm.trans l)
  have eq := respects 1 A ((mappingGen_eq_iff k _ _).mp h).some
  rw [Wide.square,action,action]
  erw [action (leg_exists q z).choose x]
  change (push 1 A (leg_exists q z).choose ≫ push 1 A f).hom (edgeClass _ x) =
    (push 1 A (inc w i)).hom (edgeClass _ x)
  rw [push_comp,e,eq]
  rfl

/-- Record the actual edge in the space nerve as well as the relative
extension statement about this same choice of coherent comparison. -/
def Carries (A : Ch k) (w : ConeData g 0) (r : Bounds J)
    (q : ConeData (piece g r) 0) (a : ConeData (piece g r) 1)
    (V : Finset (loops A (tip w))) : Prop :=
  ImageTest (Spaces.toSpaces A) (part r).ι w q a ∧
  ∃ f : tip q ⟶ tip w, a.tip = edge f ∧
    (applyCone (Spaces.toSpaces A) a).tip = edge (Spaces.post A f) ∧
    ∀ x ∈ V, ∃ z : loops A (tip q), Based (send A f z) x

variable [IsFiltered J]

theorem on_window (A : Ch k) (V : Finset (loops A (tip w)))
    (lift : ∀ x ∈ V, ∃ i, vertex i ∈ (part r).obj (op ⦋0⦌) ∧
      ∃ z : loops A (Wide.stage g i), Based (send A (inc w i) z) x)
    (hq : IsColimitVertex (piece g r) q)
    (s : (under (piece g r)).δ 1 a = q)
    (t : (under (piece g r)).δ 0 a = (restrict (part r).ι rfl).app _ w) :
    Carries A w r q a V := by
  obtain ⟨f,e⟩ := chain_of_edge (X := tip q) (Y := tip w) a.tip
    ((congrArg ConeData.tip s).trans (simplicialNerveVertices.injective rfl))
    ((congrArg ConeData.tip t).trans (simplicialNerveVertices.injective rfl))
  refine ⟨window_test (g := g) (w := w) (q := q) (a := a) A r hq s t,f,e,
    (congrArg ((Spaces.toSpaces A).app _) e).trans (Spaces.edge_post A _),?_⟩
  intro x hx
  obtain ⟨i,h,z,u⟩ := lift x hx
  exact ⟨_,Wide.square.mpr ((Wide.square.mp
    (compare_leg (w := w) (r := r) (i := i) h s t e z)).trans (Wide.square.mp u))⟩

end GLCFoundations.FilteredField.Probe
