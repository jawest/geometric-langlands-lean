import GLCProjectiveRigidLineGlobal
import GLCProjectiveRigidLineFrames

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.RigidLine
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation:max "𝒪" X:max => SheafOfModules.unit (Scheme.ringCatSheaf X)

/-! Compatibility means equality as actual sheaf maps on Spec k, using the canonical comparison of iterated pullbacks. -/
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "Z" => space k
local notation:max "B" R:max => Spec (CommRingCat.of R)
local notation "Y₀" => model k
local notation "ι₀" => AFrame.inclusion k
variable {S : (space k).Modules}


def Compatible (τ : (pull ι₀).obj S ≅ 𝒪 Y₀)
    (o : (pull (origin k)).obj S ≅ 𝒪 (B K)) : Prop :=
  via ι₀ (point k) _ (square k) τ = via (origin k) (drop k) _ rfl o

theorem compatible_iff (e : S ≅ 𝒪 Z) (τ : (pull ι₀).obj S ≅ 𝒪 Y₀) :
    Compatible τ (restrict (origin k) e) ↔ restrict ι₀ e = τ := by
  unfold Compatible
  rw [via_restrict, ← via_restrict ι₀ (point k) _ (square k) e]
  exact ⟨fun h => (via_inj ι₀ (point k) _ (square k) (point_inj k) h).symm,
    fun h => by rw [h]⟩

theorem split_drop : drop k ≫ Spec.map
    (CommRingCat.ofHom (TrivSqZeroExt.inlHom k k)) = 𝟙 _ := by
  unfold drop
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ => rfl))

theorem compatible_exists (e : S ≅ 𝒪 Z) (τ : (pull ι₀).obj S ≅ 𝒪 Y₀) :
    ∃ o : (pull (origin k)).obj S ≅ 𝒪 (B K), Compatible τ o := by
  let v := via ι₀ (point k) _ (square k) τ
  let c := (pullCompIso (drop k) (origin k)).app S
  obtain ⟨o,ho⟩ := restrict_onto (drop k) (restrict (origin k) e) _ (split_drop (k := k))
    (c ≪≫ v)
  refine ⟨o,?_⟩
  change v = via (origin k) (drop k) _ rfl o
  apply Iso.ext
  have h := congrArg Iso.hom ho
  change (pull (drop k)).map o.hom ≫ (pullUnitIso (drop k)).hom = c.hom ≫ v.hom at h
  simp only [via, Charts.onOverlap, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [h]
  exact (c.inv_hom_id_assoc _).symm

theorem prescribed (e : S ≅ 𝒪 Z) (τ : (pull ι₀).obj S ≅ 𝒪 Y₀)
    (o : (pull (origin k)).obj S ≅ 𝒪 (B K)) (h : Compatible τ o) :
    ∃! f : S ≅ 𝒪 Z, restrict ι₀ f = τ ∧ restrict (origin k) f = o := by
  obtain ⟨f,hf⟩ := restrict_onto (origin k) e (structureMap k) (section_base k) o
  refine ⟨f,⟨(compatible_iff f τ).mp (hf.symm ▸ h),hf⟩,?_⟩
  exact fun g hg => restrict_inj _ (origin_inj k) (hg.2.trans hf.symm)

end
end GLC1.ProjectiveLine.RigidLine
