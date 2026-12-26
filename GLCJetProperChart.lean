import GLCJetClosedPair
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! The valuative lift for standard binary Proj uses either affine coordinate.
The reciprocal chart is entered only at a nonzero fraction-field coordinate. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Puncture Puncture.Full GLC1.ProjectiveLine
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "sp" A:max => Spec (CommRingCat.of A)
variable (k : Type u) [Field k]
local notation "P" => Polynomial k
local notation "D" => Localization.Away (Polynomial.X : P)

theorem binary_cover (z : Standard.ProjLine k) :
    ∃ b, z ∈ Set.range (projLeg k b).base := by
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (show z ∈ ⨆ i, Standard.patch k i from by rw [Standard.covers]; exact Set.mem_univ z)
  rw [← Standard.image k i] at hi
  fin_cases i
  · exact ⟨false, hi⟩
  · exact ⟨true, hi⟩

variable {k} {K : Type u} [Field K]

/-- Transition in homogeneous coordinates, with no algebraic closure assumption. -/
theorem change_point (g h : P →+* K) (c : ∀ a, g (Polynomial.C a) = h (Polynomial.C a))
    (v : g Polynomial.X * h Polynomial.X = 1) :
    Spec.map (CommRingCat.ofHom g) ≫ projLeg k false =
      Spec.map (CommRingCat.ofHom h) ≫ projLeg k true := by
  have hu : IsUnit (g Polynomial.X) := isUnit_of_mul_eq_one _ _ v
  let q : D →+* K := IsLocalization.Away.lift (Polynomial.X : P) (g := g) hu
  have e (p : P) : q (algebraMap P D p) = g p := IsLocalization.Away.lift_eq _ _ _
  have e₀ : q.comp (algebraMap P D) = g := RingHom.ext e
  have e₁ : q.comp (reciprocal k) = h := by
    apply Polynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,reciprocal_C,e,c]
    · apply hu.mul_right_inj.mp
      rw [v,RingHom.comp_apply,← e,← map_mul,reciprocal_X,map_one]
  have t := congrArg (fun f => Spec.map (CommRingCat.ofHom q) ≫ f) (proj_pushout k).w
  simp only [← Category.assoc,firstEdge,basicIn,secondEdge,← Spec.map_comp,
    ← CommRingCat.ofHom_comp,e₀,e₁] at t
  exact t

theorem chart_point (p : sp K ⟶ Standard.ProjLine k) :
    ∃ (b : Bool) (g : P →+* K), Spec.map (CommRingCat.ofHom g) ≫ projLeg k b = p := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (sp K))
  obtain ⟨b,h⟩ := binary_cover k (p.base x)
  haveI : IsOpenImmersion (projLeg k b) := Standard.inclusion_open _ _
  have e : Set.range p.base ⊆ Set.range (projLeg k b).base := by
    rintro _ ⟨y,rfl⟩
    rwa [Subsingleton.elim y x]
  let q := IsOpenImmersion.lift (projLeg k b) p e
  refine ⟨b,(Spec.preimage q).hom,?_⟩
  change Spec.map (Spec.preimage q) ≫ _ = _
  rw [Spec.map_preimage]
  exact IsOpenImmersion.lift_fac _ _ _

variable (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
  [Algebra R K] [IsFractionRing R K]

theorem integral_point (p : sp K ⟶ Standard.ProjLine k) :
    ∃ (b : Bool) (g : P →+* K), Spec.map (CommRingCat.ofHom g) ≫ projLeg k b = p ∧
      IsLocalization.IsInteger R (g Polynomial.X) := by
  obtain ⟨b,g,hg⟩ := chart_point p
  by_cases hi : IsLocalization.IsInteger R (g Polynomial.X)
  · exact ⟨b,g,hg,hi⟩
  have hinv := (ValuationRing.isInteger_or_isInteger R (g Polynomial.X)).resolve_left hi
  have hn : g Polynomial.X ≠ 0 := by
    intro e
    exact hi ⟨0,by rw [map_zero,e]⟩
  let h := Polynomial.eval₂RingHom (g.comp Polynomial.C) (g Polynomial.X)⁻¹
  have hc (a : k) : g (Polynomial.C a) = h (Polynomial.C a) := by
    change _ = Polynomial.eval₂ _ _ _
    rw [Polynomial.eval₂_C]; rfl
  have hx : h Polynomial.X = (g Polynomial.X)⁻¹ := Polynomial.eval₂_X _ _
  have hu : g Polynomial.X * h Polynomial.X = 1 := hx ▸ mul_inv_cancel₀ hn
  refine ⟨!b,h,?_,hx.symm ▸ hinv⟩
  rw [← hg]
  cases b
  · exact (change_point g h hc hu).symm
  · exact change_point h g (fun a => (hc a).symm) ((mul_comm _ _).trans hu)

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
