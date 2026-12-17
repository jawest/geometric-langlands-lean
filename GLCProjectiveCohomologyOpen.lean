import GLCProjectiveCohomologyFractions
import GLCProjectiveCohomologyPairs
import GLCProjectiveCohomologyResolution

/-! Pass the two-open difference property to open subschemes, isomorphic module sheaves and ordinary direct images. -/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace GLC1.ProjectiveLine.Cohomology
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

open AlgebraicGeometry GLCSchemeModulePullback GLCAffineCartier.Forms
variable {Y Z : Scheme.{u}}
local notation "O" A => SheafOfModules.unit (Scheme.ringCatSheaf A)

theorem pairs_iso {M N : Y.Modules} (e : M ≅ N)
    (h : PairwiseLifts (underlying N)) : PairwiseLifts (underlying M) := by
  let i := (SheafOfModules.toSheaf Y.ringCatSheaf).mapIso e
  intro U V x
  obtain ⟨a, b, hab⟩ := h U V (app i.hom _ x)
  refine ⟨app i.inv _ a, app i.inv _ b, ?_⟩
  change res (underlying M) _ (app i.inv U a) - res (underlying M) _ (app i.inv V b) = x
  rw [natural, natural, ← map_sub, hab]
  exact congrArg (fun l : underlying M ⟶ underlying M => app l _ x) i.hom_inv_id

theorem pairs_push (f : Y ⟶ Z) (M : Y.Modules) (h : PairwiseLifts (underlying M)) :
    PairwiseLifts (underlying ((push f).obj M)) := by
  intro U V x
  exact h (f ⁻¹ᵁ U) (f ⁻¹ᵁ V) x

private theorem app_res (f : Y ⟶ Z) {U V : Z.Opens} (e : V ≤ U) (a : Γ(Z,U)) :
    res (underlying (O Y)) (f.preimage_le_preimage_of_le e) (f.app U a) =
      f.app V (Z.presheaf.map (homOfLE e).op a) :=
  CategoryTheory.congr_fun (f.naturality (homOfLE e).op).symm a

theorem pairs_open (f : Y ⟶ Z) [IsOpenImmersion f]
    (h : PairwiseLifts (underlying (O Z))) : PairwiseLifts (underlying (O Y)) := by
  intro U V
  rw [← f.preimage_image_eq U, ← f.preimage_image_eq V]
  intro x
  let A := f ''ᵁ U
  let B := f ''ᵁ V
  haveI := f.isIso_app (A ⊓ B) (inf_le_left.trans (Set.image_subset_range _ _))
  obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (f.app (A ⊓ B))).surjective x
  obtain ⟨a, b, hab⟩ := h A B y
  refine ⟨f.app A a, f.app B b, ?_⟩
  refine (congrArg₂ (· - ·) (app_res f (show A ⊓ B ≤ A from inf_le_left) a)
    (app_res f (show A ⊓ B ≤ B from inf_le_right) b)).trans ?_
  change f.app (A ⊓ B) (res (underlying (O Z)) inf_le_left a) -
    f.app (A ⊓ B) (res (underlying (O Z)) inf_le_right b) = x
  rw [← map_sub, hab, hy]

theorem pairs_line (k : Type u) [Field k] : PairwiseLifts (underlying (O (line k))) :=
  fun U V c => partial_fractions U V c

end
end GLC1.ProjectiveLine.Cohomology
