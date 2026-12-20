import GLCApexGlueNamed
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open Simplicial Opposite SimplicialCategory
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace GLCFoundations.ApexGlue
open scoped Classical FieldStages.Weights
open FieldStages.Weights (Ch ambient)
open CoherentNerve CoherentNerve.Cocones FilteredField
open FieldStages.Weights.Telescope.Idem.Transfer (chain_of_edge namedLeg sides single)
open FilteredField.Windows (flat Batch)
open FilteredField.Wide (objAt tip leg_exists post readPost)
open Neighborhood (Window)
open ApexNet (Index)
variable {k : Type u} [Field k] {X Y A B T : Ch k} {K : SSet.{u+1}}
  {n : ℕ} {d : K ⟶ ambient k}

variable {x : ApexNet.Local d} (a : ApexNet.Plan x (𝟙 (Index K)))
  {i j : Window K}

abbrev node (i : Window K) : Index K _⦋0⦌ := ComposableArrows.mk₀ i

abbrev stage (i : Window K) := objAt a.apex (node i)

theorem name (i : Window K) : (x.atW i).tip = Right.point (stage a i) :=
  (a.at_vertex (node i)).symm.trans (simplicialNerveVertices.injective rfl)

abbrev inside (i : Window K) (v : (i.val : SSet) _⦋0⦌) :=
  named (x.atW i) (name a i) v

abbrev arrow (e : i ≤ j) : Index K _⦋1⦌ := ComposableArrows.mk₁ (homOfLE e)

theorem source (e : i ≤ j) : (Index K).δ 1 (arrow e) = node i := ComposableArrows.ext₀ rfl

theorem dest (e : i ≤ j) : (Index K).δ 0 (arrow e) = node j := ComposableArrows.ext₀ rfl

theorem transition_exists (e : i ≤ j) :
    ∃ f : stage a i ⟶ stage a j, a.apex.app _ (arrow e) = edge f :=
  chain_of_edge _
    ((FunctorToTypes.naturality _ _ a.apex (SimplexCategory.δ (1 : Fin 2)).op _).symm.trans
      ((congrArg (a.apex.app _) (source e)).trans (simplicialNerveVertices.injective rfl)))
    ((FunctorToTypes.naturality _ _ a.apex (SimplexCategory.δ (0 : Fin 2)).op _).symm.trans
      ((congrArg (a.apex.app _) (dest e)).trans (simplicialNerveVertices.injective rfl)))

abbrev transition (e : i ≤ j) := (transition_exists a e).choose

/-- Read the mixed triangle on the actual flag comparison. -/
theorem commute (e : i ≤ j) (v : (i.val : SSet) _⦋0⦌) :
    gen (inside a i v ≫ transition a e) =
      gen (inside a j ((Neighborhood.inc (show i.val ≤ j.val from e)).app _ v)) := by
  let z := ApexNet.edge a e
  have t : z.tip = edge (transition a e) :=
    (a.at_simplex (arrow e) i le_rfl).trans (transition_exists a e).choose_spec
  obtain ⟨l,r,w⟩ := sides v (ApexNet.ends a e).1 (ApexNet.ends a e).2
  rw [gen_comp]
  exact (gen_triangle _ _ _ (z.cells.app _ v) ⟨l.trans (named_exists _ (name a i) v).choose_spec,
    r.trans t,w.trans (named_exists _ (name a j) _).choose_spec⟩).symm

theorem stage_detect (i : Window K) {f g : stage a i ⟶ T}
    (p : ∀ v, gen (inside a i v ≫ f) = gen (inside a i v ≫ g)) :
    gen f = gen g := by
  letI := window_small i
  exact named_detect (of_finite i.property.2.2) (x.initial i) (name a i) p

theorem along (q : ConeData a.apex 0) (e : i ≤ j) :
    gen (transition a e ≫ leg q (node j)) = gen (leg q (node i)) :=
  compatible q _ _ (arrow e) (source e) (dest e) _ (transition_exists a e).choose_spec

end GLCFoundations.ApexGlue
