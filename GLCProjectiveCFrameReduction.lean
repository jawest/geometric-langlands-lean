import GLCProjectiveCFrameObserve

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
theorem overlap_drop (i : Side.{u}) :
    observe (Weight.laurent (Cubic.reduce k)) (common (Base k)) (framedCommon q 1 i) =
    post (inclusion k) (v₀) _ route_drop
      ((schemeAdj (inclusion k)).homEquiv _ _ τ.hom) (toPushUnit (v₀)) := by
  have H := congrArg (fun a => post (fiber k ≫ chart (Base k) i) (j i) (ρ ≫ common (Base k))
    (by rw [← Category.assoc, commute, Category.assoc, opening, route]) a (toPushUnit (j i)))
      (chart_drop τ q hf i)
  dsimp only at H
  rw [triple _ _ _ _ _ _ _ (commute k i)] at H
  have J := triple (inclusion k) (chartMap k i) _ (inclusion_chart k i)
    (j i) _ (ρ ≫ common (Base k)) (Cartier.Global.common_chart k i)
    (by rw [← Category.assoc, commute, Category.assoc, opening, route])
    ((schemeAdj (inclusion k)).homEquiv _ _ τ.hom) (𝟙 _)
  rw [Category.id_comp, Category.id_comp] at J
  rw [← J, ← H]
  exact formula (Cubic.res (Base k) i) (Weight.laurent (Cubic.reduce k))
    (chart (Base k) i) (common (Base k)) (route (Base k) i) (q i) (line 1 i) (by cases i <;> rfl)

include hf in
theorem overlap_one : Weight.laurent (Cubic.reduce k) (transition q).val = 1 := by
  refine read_one (Weight.laurent (Cubic.reduce k)) (common (Base k))
    (framedCommon q 1 Side.infinity) (framedCommon q 1 Side.zero) _ (comparison q) ?_
  exact (overlap_drop τ q hf Side.zero).trans (overlap_drop τ q hf Side.infinity).symm

include hf in
theorem small : NilGauge.Small (ideal k) ((transition q).val - 1) := by
  intro n
  rw [← Cubic.kernel,RingHom.mem_ker,← Weight.coeff_change,map_sub,overlap_one τ q hf,
    map_one,sub_self]
  rfl

end
end GLC1.ProjectiveLine.CFrame
