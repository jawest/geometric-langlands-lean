import GLCApexGlueDetect
import GLCApexGlueRealize
import GLCApexGlueCaps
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

/-- Existence of a map in the homotopy category with all the
prescribed composites. The hypothesis on x is full initiality. -/
theorem factor [Small.{u} (Rungs.Cell K)] (c : Caps K)
    {x : ConeData d 0} (hx : IsColimitVertex d x)
    {b : ∀ i : K _⦋0⦌, objAt d i ⟶ T} (hb : Compatible b) :
    ∃ f : tip x ⟶ T, ∀ i, gen (leg x i ≫ f) = gen (b i) := by
  let g := fieldCohomologyModelProjection T
  let r := fieldCohomologyModelMap T
  have e : gen (g ≫ r) = gen (𝟙 T) :=
    (mappingGen_eq_iff k _ _).mpr ⟨(fieldCohomologyModelHomotopy T).symm⟩
  have p : Compatible (d:=d) (fun i => b i ≫ g) := by
    intro i j y s t f q
    rw [← assoc,gen_comp (f ≫ _),hb i j y s t f q,← gen_comp]
  obtain ⟨u,h⟩ := factor_flat c hx (fun _ _ => rfl) p
  refine ⟨u ≫ r,fun i => ?_⟩
  rw [← assoc,gen_comp (leg x i ≫ u),h,← gen_comp,assoc,gen_comp (b i),e,
    ← gen_comp,comp_id]

/-- Read the actual legs with a specified name for the tip. -/
theorem named_exists (x : ConeData d 0) (e : x.tip = Right.point X) (i : K _⦋0⦌) :
    ∃ f : objAt d i ⟶ X, x.cells.app _ i = edge f :=
  chain_of_edge _ ((namedLeg i x).src_eq.trans (simplicialNerveVertices.injective rfl))
    ((namedLeg i x).tgt_eq.trans e)

abbrev named (x : ConeData d 0) (e : x.tip = Right.point X) (i : K _⦋0⦌) :=
  (named_exists x e i).choose

theorem tip_eq {x : ConeData d 0} (e : x.tip = Right.point X) : tip x = X :=
  congrArg simplicialNerveVertices e

theorem named_leg (x : ConeData d 0) (e : x.tip = Right.point (tip x)) (i : K _⦋0⦌) :
    named x e i = leg x i :=
  edge_injective ((named_exists x e i).choose_spec.symm.trans (leg_exists x i).choose_spec)

theorem named_compatible (x : ConeData d 0) (e : x.tip = Right.point X) :
    Compatible (named x e) := by
  have q := tip_eq e
  subst X
  rw [show named x e = leg x from funext (named_leg x e)]
  exact compatible x

theorem named_detect [Small.{u} (Rungs.Cell K)] (c : Caps K) {x : ConeData d 0}
    (hx : IsColimitVertex d x) (e : x.tip = Right.point X) {f g : X ⟶ Y}
    (p : ∀ i, gen (named x e i ≫ f) = gen (named x e i ≫ g)) : gen f = gen g := by
  have q := tip_eq e
  subst X
  exact detect c hx (fun i => by simpa only [named_leg] using p i)

theorem named_factor [Small.{u} (Rungs.Cell K)] (c : Caps K) {x : ConeData d 0}
    (hx : IsColimitVertex d x) (e : x.tip = Right.point X)
    {b : ∀ i : K _⦋0⦌, objAt d i ⟶ T} (hb : Compatible b) :
    ∃ f : X ⟶ T, ∀ i, gen (named x e i ≫ f) = gen (b i) := by
  have q := tip_eq e
  subst X
  simpa only [named_leg] using factor c hx hb

end GLCFoundations.ApexGlue
