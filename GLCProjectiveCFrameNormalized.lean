import GLCProjectiveCFrameFrames

/-! A gauge reducing to the identity preserves the specified special-fibre map on both charts. -/

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace ModuleCat
open GLCSchemeModulePullback GLCSchemeModuleComposition GLCAffineCartier.Regular
namespace GLC1.ProjectiveLine.CFrame
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
open Polynomial TwoChart Cubic
open AFrame (LocallyLine leg leg_bijective leg_onto locally_pull)
variable {k : Type u} [Field k]
local notation "𝒪" X => SheafOfModules.unit (Scheme.ringCatSheaf X)
local notation "A" => (Base k)[X]
local notation "B" => LaurentPolynomial (Base k)
local notation "R" => Spec (CommRingCat.of k[X])

open NilGauge
variable {S : (space (Base k)).Modules}
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))
local notation "L₀" => glued (line (1 : Bˣ))

theorem project_one {a : Aˣ} (h : Near (ideal k) a) : Cotangent.project k a.val = 1 := by
  rw [Near, ← map_one (toLaurent («R» := Base k)), ← map_sub] at h
  change a.val.map (Cubic.reduce k) = 1
  rw [← sub_eq_zero, ← Polynomial.map_one (Cubic.reduce k), ← Polynomial.map_sub]
  ext n
  rw [coeff_map,coeff_zero,← RingHom.mem_ker,Cubic.kernel,← Weight.nat_coeff]
  exact h _

def induced (a : S ≅ L₀) : Frames S := fun i =>
  (pull (chart (Base k) i)).mapIso a ≪≫ chartIso (line 1) i

variable (f : Frames S) (hf : Reduces τ f) (g : glued (line (transition f)) ≅ glued (line 1))

theorem induced_chart (i : Side.{u}) :
    (induced (realize f ≪≫ g) i).hom = (f i).hom ≫ (readIso g i).hom := by
  rw [← restrict_realize f i]
  simp only [induced,readIso,Iso.trans_hom,Iso.symm_hom,Functor.mapIso_hom,
    Functor.map_comp,Category.assoc,Iso.hom_inv_id_assoc]

include hf in
theorem retain (hg : ∀ i, Near (ideal k) (Cubic.read g i)) :
    Reduces τ (induced (realize f ≪≫ g)) := by
  intro i
  have e : (pull (fiber k)).map (readIso g i).hom = 𝟙 _ := by
    rw [read_eq]
    exact (pull_scale (Cotangent.project k) _).mpr (project_one (hg i))
  rw [← hf i,induced_chart,Functor.map_comp,Functor.map_comp,e,Category.comp_id,← Functor.map_comp]

end
end GLC1.ProjectiveLine.CFrame
