import GLCProjectiveRigidLineUnit
import GLCProjectiveRigidLineOrigin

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

/-! A line isomorphism determines a unique horizontal isomorphism of the two tensor targets. -/
local notation "K" => DualNumber k
local notation "A" => DualNumber k[X]
local notation "Z" => space k
local notation:max "B" R:max => Spec (CommRingCat.of R)
local notation "Y₀" => model k
local notation "ι₀" => AFrame.inclusion k
variable {S : (space k).Modules}

open Cohomology
open KUniversal (omega base)
variable {F : (space k).Modules}
    (d : underlying S ⟶ underlying F) (hd : KLine.Connection (KUniversal.differential k) d)
local notation "Ω₀" => omega k


def Horizontal (e : S ≅ 𝒪 Z) (c : F ≅ Ω₀) : Prop :=
  d ≫ forgetMap c.hom = forgetMap e.hom ≫ trivialD k

theorem inverse {e : S ≅ 𝒪 Z} {c : F ≅ Ω₀} (h : Horizontal d e c) :
    trivialD k ≫ forgetMap c.inv = forgetMap e.inv ≫ d := by
  unfold Horizontal forgetMap at h
  unfold forgetMap
  let T := SheafOfModules.toSheaf (space k).ringCatSheaf
  calc
    _ = T.map e.inv ≫ T.map e.hom ≫ trivialD k ≫ T.map c.inv := by
      rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
    _ = _ := by
      rw [← Category.assoc (T.map e.hom), ← h, Category.assoc d, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

include hd in
theorem complete (e : S ≅ 𝒪 Z) : ∃! c : F ≅ Ω₀, Horizontal d e c := by
  let a : S ≅ sectionsLine (base k) := e ≪≫ unitIso k
  obtain ⟨c,hc⟩ := Infer.automatic d hd (base k) a
  let b : F ≅ Ω₀ := c ≪≫ DualForms.comparison (base k)
  have hb : Horizontal d e b := by
    have h := KLine.compare (base k) a c d hc
    change d ≫ forgetMap b.hom = forgetMap (e.hom ≫ (unitIso k).hom) ≫ DualForms.connectionK (base k) at h
    rw [show forgetMap (e.hom ≫ (unitIso k).hom) =
        forgetMap e.hom ≫ forgetMap (unitIso k).hom from Functor.map_comp _ _ _, Category.assoc] at h
    exact h
  refine ⟨b,hb,?_⟩
  intro t ht
  obtain ⟨_,hB,h⟩ := hd
  obtain ⟨C,_,j⟩ := trivial_connection k
  exact Iso.ext ((KLine.tensor_unique hB h j e.hom t.hom ht).trans
    (KLine.tensor_unique hB h j e.hom b.hom hb).symm)

include hd in
theorem free (L : AFrame.LocallyLine S) (τ : (pull ι₀).obj S ≅ 𝒪 Y₀) :
    Nonempty (S ≅ 𝒪 Z) := by
  obtain ⟨_,y,_,_,a,_⟩ := Infer.reconstruct d L τ hd
  exact ⟨Infer.trivialize y a ≪≫ (unitIso k).symm⟩

end
end GLC1.ProjectiveLine.RigidLine
