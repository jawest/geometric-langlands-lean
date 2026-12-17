import GLCProjectiveCartierFormSumColumns

/-! Diagonal form of the checked pushforward differential on scheme modules. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
open GLCSchemeModulePullback
namespace GLC1.ProjectiveLine.Cartier.FormSum
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
open TwoChart Direct PowerCover
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p]
local notation "L₀" => LaurentPolynomial k
local notation "F₀" => upstairs k p 1
local notation "F₁" => upstairs k p X
attribute [local instance] exists_biproduct PowerSum.exists_biproduct

theorem source_inclusion (i : Fin p) :
    biproduct.ι (PowerSum.line k p) i ≫ (source k p).inv =
      (PowerSum.lineIso k p i).hom ≫ (PowerSum.insert k p i).globalMap ≫
        (Global.comparison k p 1).inv := by
  rw [source, Iso.trans_inv, Iso.trans_inv, Iso.symm_inv, ← Category.assoc,
    ← Category.assoc, PowerSum.splitting_inclusion]
  change (((PowerSum.lineIso k p i).hom ≫ (PowerSum.insert k p i).globalMap ≫
    (PowerSum.pushIso k p).inv) ≫ (PowerSum.pushIso k p).hom) ≫ _ = _
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]

variable [CharP k p]

theorem differential_column (i : Fin p) :
    biproduct.ι (PowerSum.line k p) i ≫ (source k p).inv ≫ Global.pushD k p =
      entry k p i ≫ biproduct.ι (line k p) i ≫ (splitting k p).inv := by
  rw [← Category.assoc, source_inclusion, splitting_inclusion]
  change _ = entry k p i ≫ (lineIso k p i).hom ≫
    ((family k p).insert i).globalMap ≫ (Global.comparison k p X).inv
  rw [Global.pushD, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc (PowerSum.insert k p i).globalMap, ← Category.assoc,
    column, Category.assoc, Category.assoc]

theorem differential_matrix :
    (source k p).inv ≫ Global.pushD k p ≫ (splitting k p).hom =
      biproduct.map (entry k p) := by
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc (source k p).inv, ← Category.assoc, differential_column,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, biproduct.ι_map]

/-- The same matrix on the actual structure and twist direct images,
via the two checked changes of presentation. -/
def onTwists : PowerSum.directImage k p ⟶ (push (Global.power k p)).obj (Equalizer.sheaf k (-2)) :=
  (PowerSum.pushIso k p).hom ≫ (Global.comparison k p 1).inv ≫ Global.pushD k p ≫
    (pushedLine k p).hom

theorem twist_matrix :
    (PowerSum.splitting k p).inv ≫ onTwists k p ≫ (twistSplitting k p).hom =
      biproduct.map (entry k p) := by
  rw [← differential_matrix, onTwists, twistSplitting, source]
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.hom_inv_id_assoc]

end
end GLC1.ProjectiveLine.Cartier.FormSum
