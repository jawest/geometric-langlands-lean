import GLCAffineCartierReconstruction
import GLCAffineCartierFull
import Mathlib.CategoryTheory.EssentialImage

/-!
# Essential image of the two-chart module realization

The criterion is objectwise. Each restriction along a chart inclusion
must be isomorphic to the associated sheaf of some polynomial module.
No transition, Laurent modules or lifts of arrows are part of the test.
-/

open CategoryTheory AlgebraicGeometry ModuleCat Polynomial GLCSchemeModulePullback
open GLC1.ProjectiveLine.TwoChart (model chartMap Side)
namespace GLCAffineCartier.Recovery
open TwoChart Punctured Geometry Descent
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable (k : Type u) [Field k]
local notation "F" => realize (ordinary k)

def OnCharts : ObjectProperty (model k).Modules := fun M =>
  ∀ s : Side.{u}, ∃ A : ModuleCat.{u} k[X],
    Nonempty ((pull (chartMap k s)).obj M ≅ tilde A)

theorem onCharts_realize (P : Modules k) : OnCharts k ((F).obj P) := by
  intro s
  cases s
  · exact ⟨P.zero.affine, ⟨recoverZero P⟩⟩
  · exact ⟨P.infinity.affine, ⟨recoverInfinity P⟩⟩

theorem image_iff (M : (model k).Modules) : (F).essImage M ↔ OnCharts k M := by
  constructor
  · rintro ⟨P, ⟨e⟩⟩ s
    obtain ⟨A, ⟨a⟩⟩ := onCharts_realize k P s
    exact ⟨A, ⟨(pull (chartMap k s)).mapIso e.symm ≪≫ a⟩⟩
  · intro h
    obtain ⟨A, ⟨a⟩⟩ := h Side.zero
    obtain ⟨B, ⟨b⟩⟩ := h Side.infinity
    let C := canonicalChart (baseOpen k) A
    let D := canonicalChart (baseOpen k) B
    obtain ⟨P, ⟨e⟩⟩ := reconstruction C D a b
    exact ⟨P, ⟨e.symm⟩⟩

def onChartsFunctor : Modules k ⥤ (OnCharts k).FullSubcategory :=
  (OnCharts k).lift F (onCharts_realize k)

instance onChartsEssSurj : (onChartsFunctor k).EssSurj where
  mem_essImage Y := by
    obtain ⟨P, ⟨e⟩⟩ := (image_iff k Y.obj).mpr Y.property
    exact ⟨P, ⟨(OnCharts k).isoMk e⟩⟩

instance onChartsIsEquivalence : (onChartsFunctor k).IsEquivalence where
  faithful := by unfold onChartsFunctor; infer_instance
  full := by unfold onChartsFunctor; infer_instance

def onChartsEquivalence : Modules k ≌ (OnCharts k).FullSubcategory :=
  (onChartsFunctor k).asEquivalence

theorem twist_onCharts (z : ℤ) : OnCharts k (GLC1.ProjectiveLine.Equalizer.sheaf k z) := by
  intro s
  cases s
  · exact ⟨ModuleCat.of k[X] k[X], ⟨GLC1.ProjectiveLine.Charts.zeroIso k z⟩⟩
  · exact ⟨ModuleCat.of k[X] k[X], ⟨GLC1.ProjectiveLine.Charts.infinityIso k z⟩⟩

end
end GLCAffineCartier.Recovery
