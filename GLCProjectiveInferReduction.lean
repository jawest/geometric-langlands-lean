import GLCProjectiveInferRoutes
import GLCProjectiveInferScalar

open CategoryTheory Opposite AlgebraicGeometry ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.Infer
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart InfLine Effective Cartier.Direct
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)

open AFrame
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "v₀" => (j Side.zero) ≫ chartMap k Side.zero
local notation "ρ" => Spec.map (CommRingCat.ofHom (Thickening.π (thick (LaurentPolynomial k))))
local notation "𝓊" A => Iso.hom (GLCAffineTildeUnit.sheafIso (R := A))
local notation "A" => DualNumber k[X]
local notation "B" => DualNumber (LaurentPolynomial k)
variable {S : (space k).Modules} (L : LocallyLine S)
    (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))
local notation "q" => inferredFrames (charts L τ)
local notation "t" => extractedTransition q
theorem chart_drop (i : Side.{u}) :
    post (chart k i) (fiber k) _ rfl (frameLeg q i) ((𝓊 A) ≫ toPushUnit (fiber k)) =
    post (inclusion k) (chartMap k i) _ (inclusion_chart k i)
      ((schemeAdj (inclusion k)).homEquiv _ _ τ.hom) (toPushUnit (chartMap k i)) := by
  have e :
      (Charts.onOverlap (chart k i) (fiber k) _ rfl (q i)).hom ≫
        (pull (fiber k)).map (𝓊 A) ≫ (pullUnitIso (fiber k)).hom =
      (Charts.onOverlap (inclusion k) (chartMap k i) _ (inclusion_chart k i) τ).hom ≫
        (pullUnitIso (chartMap k i)).hom := by
    apply (cancel_epi ((pullCompIso (fiber k) (chart k i)).app S).hom).mp
    change _ = (reduced τ i).hom
    simp only [Charts.onOverlap, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Functor.map_comp]
    exact inferred_reduces L τ i
  have H := congrArg ((schemeAdj (fiber k ≫ chart k i)).homEquiv _ _) e
  rw [trans, trans, Adjunction.homEquiv_naturality_left, pullUnitIso_transpose,
    pullUnitIso_transpose] at H
  exact H

theorem route_drop : (v₀) ≫ inclusion k = ρ ≫ common k := by
  rw [Category.assoc, inclusion_chart, ← Category.assoc, commute, Category.assoc, opening, route]

theorem overlap_drop (i : Side.{u}) :
    (schemeAdj (common k)).homEquiv _ _
      ((framedCommon q (fun _ => 1) i).hom ≫ (𝓊 B) ≫ toPushUnit ρ) =
    post (inclusion k) (v₀) _ route_drop
      ((schemeAdj (inclusion k)).homEquiv _ _ τ.hom) (toPushUnit (v₀)) := by
  have H := congrArg (fun a => post (fiber k ≫ chart k i) (j i) (ρ ≫ common k)
    (by rw [← Category.assoc, commute, Category.assoc, opening, route]) a (toPushUnit (j i)))
      (chart_drop L τ i)
  dsimp only at H
  rw [triple _ _ _ _ _ _ _ (commute k i)] at H
  have J := triple (inclusion k) (chartMap k i) _ (inclusion_chart k i)
    (j i) _ (ρ ≫ common k) (Cartier.Global.common_chart k i)
    (by rw [← Category.assoc, commute, Category.assoc, opening, route])
    ((schemeAdj (inclusion k)).homEquiv _ _ τ.hom) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at J
  rw [← J, ← H]
  have H₁ : (schemeAdj (common k)).homEquiv _ _
      (framedCommon q (fun _ => 1) i).hom ≫ (push (common k)).map (𝓊 B) =
      post (chart k i) (opening k i) (common k) (route k i)
        (frameLeg q i) ((𝓊 A) ≫ toPushUnit (opening k i)) := by
    have P : (schemeAdj (common k)).homEquiv _ _ (framedCommon q (fun _ => 1) i).hom =
        post (chart k i) (opening k i) (common k) (route k i) (frameLeg q i)
          (edge (Effective.res k i) 1) :=
      trans (chart k i) (opening k i) (common k) (route k i) (q i)
        (edgeIso (Effective.res k i) 1).hom
    have E : edge (Effective.res k i) 1 ≫ (push (opening k i)).map (𝓊 B) =
        (𝓊 A) ≫ toPushUnit (opening k i) := unweighted (Effective.res k i)
    rw [P, after, E]
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right,H₁]
  exact triple (chart k i) (opening k i) (common k) (route k i)
    ρ _ _ rfl rfl (frameLeg q i) (𝓊 A)

theorem normalized : (t).val.fst = 1 := by
  apply detect (Thickening.π (thick (LaurentPolynomial k))) (t).val
  apply (cancel_epi (framedCommon q (fun _ => 1) Side.zero).hom).mp
  rw [← Category.assoc, ← normalizedCommon_zero, extracted_agrees]
  apply ((schemeAdj (common k)).homEquiv _ _).injective
  exact (overlap_drop L τ Side.infinity).trans (overlap_drop L τ Side.zero).symm

end
end GLC1.ProjectiveLine.Infer
