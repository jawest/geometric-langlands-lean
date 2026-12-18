import GLCProjectiveCFrameReduction
import GLCProjectiveCFramePresent

/-! Normalize the transition and recover horizontal isomorphisms from a chosen trivial reduction. -/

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
local notation "T" => Spec (CommRingCat.of A)
local notation "R" => Spec (CommRingCat.of k[X])

open NilGauge Cotangent Cohomology
open Effective (forgetMap)
variable {S : (space (Base k)).Modules}
  (τ : (pull (inclusion k)).obj S ≅ 𝒪 (model k))
local notation "F₀" => glued (form (1 : Bˣ))
local notation "L₀" => glued (line (1 : Bˣ))

variable (f : Frames S) (hf : Reduces τ f)

include hf in
theorem normalize :
    ∃ u v : Aˣ, origin u = 1 ∧ Near (ideal k) u ∧ Near (ideal k) v ∧
      ∃ e : transition f = product u⁻¹ v, Reduces τ (induced (realize f ≪≫ onLine e)) := by
  obtain ⟨u,v,h₀,hu,hv,e⟩ := normalized_gauge (Cubic.nil k) (small τ f hf)
  refine ⟨u,v,h₀,hu,hv,e,retain τ f hf (onLine e) ?_⟩
  intro i
  rw [show Cubic.read (onLine e) = factors u v from read_iso (line_square e)]
  cases i
  · exact hu
  · exact hv

include hf in
/-- In any lifts, the extracted transition and the regular potentials of
its normalized gauge present the original relative connection. -/
theorem signed_frames {F : (space (Base k)).Modules}
    (d : underlying S ⟶ underlying F) (hd : Connection (signedD k) d) :
    ∃ (w : A × A) (h : Compatible (transition f) w) (c : F ≅ glued (form (transition f))),
      d ≫ forgetMap c.hom = forgetMap (realize f).hom ≫ nabla k h := by
  obtain ⟨u,v,_,_,_,e,_⟩ := normalize τ f hf
  exact ⟨potentials u⁻¹ v,present d hd f e⟩

/-- No chart frames or potentials are supplied. The horizontal isomorphism
preserves the given reduction on both charts and acts on the tensor pairing
by the identity on differentials. -/
theorem recover (L : LocallyLine S) {F : (space (Base k)).Modules}
    (d : underlying S ⟶ underlying F) (hd : Connection (signedD k) d) :
    ∃ (a : S ≅ L₀) (c : F ≅ F₀), Reduces τ (induced a) ∧
      d ≫ forgetMap c.hom = forgetMap a.hom ≫ nabla k (Cubic.trivial («R» := Base k)) ∧
      ∀ U w m, c.hom.val.app (op U) (hd.choose.app U w m) =
        (pairing (Cubic.trivial («R» := Base k))).app U w (a.hom.val.app (op U) m) := by
  obtain ⟨u,v,_,_,_,e,h⟩ := normalize τ (frames τ L) (compatible_frames τ L)
  let a := realize (frames τ L) ≪≫ onLine e
  obtain ⟨c,hc⟩ := automatic d hd a
  exact ⟨a,c,h,hc,tensor_square hd.choose_spec.2
    (signed_connection (Cubic.trivial («R» := Base k))).choose_spec.2 a.hom c.hom hc⟩

end
end GLC1.ProjectiveLine.CFrame
