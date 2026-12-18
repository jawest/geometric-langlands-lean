import GLCProjectiveCFrameFrames

/-! On the reduced Laurent overlap both lifted frames induce the same map, since the two restrictions started from one global choice. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 310000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])

open Infer (post triple after unweighted)
open Effective (edge edgeIso)
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
local notation "v₀" => (j Side.zero) ≫ chartMap k Side.zero
local notation "ρ" => Spec.map (CommRingCat.ofHom (Weight.laurent (Cubic.reduce k)))
local notation "𝓊" P => Iso.hom (GLCAffineTildeUnit.sheafIso («R» := P))
variable {S : (space (Base k)).Modules}
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k)) (q : Frames S) (hf : Reduces τ q)

include hf in
theorem chart_drop (i : Side.{u}) :
    post (chart (Base k) i) (fiber k) _ rfl (frameLeg q i) ((𝓊 A) ≫ toPushUnit (fiber k)) =
    post (inclusion k) (chartMap k i) _ (inclusion_chart k i)
      ((schemeAdj (inclusion k)).homEquiv _ _ τ.hom) (toPushUnit (chartMap k i)) := by
  have e :
      (Charts.onOverlap (chart (Base k) i) (fiber k) _ rfl (q i)).hom ≫
        (pull (fiber k)).map (𝓊 A) ≫ (pullUnitIso (fiber k)).hom =
      (Charts.onOverlap (inclusion k) (chartMap k i) _ (inclusion_chart k i) τ).hom ≫
        (pullUnitIso (chartMap k i)).hom := by
    apply (cancel_epi ((pullCompIso (fiber k) (chart (Base k) i)).app S).hom).mp
    change _ = (reduced τ i).hom
    simp only [Charts.onOverlap, Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp,
      Iso.symm_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Category.assoc, ← Functor.map_comp]
    exact hf i
  have H := congrArg ((schemeAdj (fiber k ≫ chart (Base k) i)).homEquiv _ _) e
  rw [Infer.trans, Infer.trans, Adjunction.homEquiv_naturality_left, pullUnitIso_transpose,
    pullUnitIso_transpose] at H
  exact H

theorem route_drop : (v₀) ≫ inclusion k = ρ ≫ common (Base k) := by
  rw [Category.assoc, inclusion_chart, ← Category.assoc, commute, Category.assoc, opening, route]

theorem append_unit {Y W D : Scheme.{u}} (π : W ⟶ Y) (g : D ⟶ W)
    {N : Y.Modules} {M : W.Modules} (a : (pull π).obj N ⟶ M) (b : M ⟶ 𝒪 W)
    {l : N ⟶ (push π).obj (𝒪 W)}
    (h : (schemeAdj π).homEquiv _ _ a ≫ (push π).map b = l) :
    (schemeAdj π).homEquiv _ _ (a ≫ b ≫ toPushUnit g) =
      post π g _ rfl l (toPushUnit g) := by
  rw [← Category.assoc,Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_right,h]
  rfl

theorem edge_unit {P Q : Type u} [CommRing P] [CommRing Q]
    (φ : P →+* Q) {Y : Scheme.{u}} {N : Y.Modules}
    (π : Spec (CommRingCat.of P) ⟶ Y) (w : Spec (CommRingCat.of Q) ⟶ Y)
    (h : Spec.map (CommRingCat.ofHom φ) ≫ π = w)
    (a : (pull π).obj N ≅ tilde (ModuleCat.of P P)) (t : Qˣ) (ht : t = 1) :
    (schemeAdj w).homEquiv _ _ ((Charts.onOverlap π _ w h a).hom ≫ (edgeIso φ t).hom) ≫
      (push w).map (𝓊 Q) =
    post π _ w h ((schemeAdj π).homEquiv _ _ a.hom)
      ((𝓊 P) ≫ toPushUnit (Spec.map (CommRingCat.ofHom φ))) := by
  subst t
  rw [Infer.trans,after,← unweighted φ]
  rfl

end
end GLC1.ProjectiveLine.CFrame
