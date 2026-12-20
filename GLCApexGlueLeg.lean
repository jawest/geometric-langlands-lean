import GLCApexGlueSize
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

abbrev leg (x : ConeData d 0) (i : K _⦋0⦌) := (leg_exists x i).choose

/-- Compatibility is tested on every actual edge of the indexing
simplicial set, including parallel arrows. -/
def Compatible (b : ∀ i : K _⦋0⦌, objAt d i ⟶ T) :=
  ∀ (i j : K _⦋0⦌) (y : K _⦋1⦌), K.δ 1 y = i → K.δ 0 y = j →
    ∀ f : objAt d i ⟶ objAt d j, d.app _ y = edge f → gen (f ≫ b j) = gen (b i)

theorem compatible (x : ConeData d 0) : Compatible (leg x) := by
  intro i j y s t f e
  let w := x.cells.app (op ⦋1⦌) y
  have b : (ambient k).δ 2 w = edge f := by
    change (ambient k).map (SimplexCategory.δ (2 : Fin 3)).op _ = _
    rw [show SimplexCategory.δ (2 : Fin 3) = front 1 0 by ext a : 3; fin_cases a <;> rfl]
    exact (congrFun (NatTrans.congr_app x.base _) y).trans e
  have r (a : Fin 2) : (ambient k).δ a.castSucc w = x.cells.app _ (K.δ a y) := by
    change (ambient k).map (SimplexCategory.δ a.castSucc).op _ = _
    rw [show SimplexCategory.δ a.castSucc = both (SimplexCategory.δ a) (𝟙 ⦋0⦌) by
      ext b : 3; fin_cases a <;> fin_cases b <;> rfl]
    exact (congrFun (x.cells.naturality (SimplexCategory.δ a).op) y).symm
  rw [gen_comp]
  exact (gen_triangle _ _ _ w ⟨b,
    (r 0).trans ((congrArg (x.cells.app _) t).trans (leg_exists x j).choose_spec),
    (r 1).trans ((congrArg (x.cells.app _) s).trans (leg_exists x i).choose_spec)⟩).symm

theorem triangle {x y : ConeData d 0} (a : ConeData d 1)
    (s : (under d).δ 1 a = x) (t : (under d).δ 0 a = y)
    (f : tip x ⟶ tip y) (e : a.tip = edge f) (i : K _⦋0⦌) :
    gen (leg x i ≫ f) = gen (leg y i) := by
  obtain ⟨u,q,b⟩ := readPost i s t e
  have h : u = leg y i := edge_injective (q.symm.trans (leg_exists y i).choose_spec)
  exact b.symm.trans (congrArg gen h)

theorem cancel_model {f g : X ⟶ Y}
    (e : gen (f ≫ fieldCohomologyModelProjection Y) =
      gen (g ≫ fieldCohomologyModelProjection Y)) : gen f = gen g := by
  have p : gen (fieldCohomologyModelProjection Y ≫ fieldCohomologyModelMap Y) = gen (𝟙 Y) :=
    (mappingGen_eq_iff k _ _).mpr ⟨(fieldCohomologyModelHomotopy Y).symm⟩
  have h := congrArg (fun m => m ≫ gen (fieldCohomologyModelMap Y)) e
  simp only [gen_comp,assoc] at h
  simp only [← gen_comp (fieldCohomologyModelProjection Y),p,gen_id,comp_id] at h
  exact h

end GLCFoundations.ApexGlue
