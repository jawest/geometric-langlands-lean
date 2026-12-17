import GLCProjectiveRelativeForms
import GLCProjectiveSourcePoint

/-! On the signed Čech–de Rham model, ordinary pullback annihilates the residue line. Inverse Cartier from the form row preserves its generator. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Relative
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry Polynomial TwoChart Forms DeRham Cech Sections KaehlerDifferential
open LaurentPolynomial (T)
variable (k : Type u) [Field k] (p : ℕ) [NeZero p] [CharP k p]
local notation "L₀" => LaurentPolynomial k
local notation "S₀" => onChart k p Side.zero
local notation "S∞" => onChart k p Side.infinity
local notation "Sₓ" => onOverlap k p

def powerPair : Pairs k →ₗ[k] Pairs k := (S₀).i₀.prodMap (S∞).i₀

def powerMiddle : Middle k →ₗ[k] Middle k :=
  (Sₓ).i₀.prodMap (0 : Pairs k →ₗ[k] Pairs k)

theorem square_zero (s : Pairs k) :
    dZero k (powerPair k p s) = powerMiddle k p (dZero k s) := by
  refine Prod.ext (power_square k p s).symm ?_
  exact Prod.ext ((S₀).closed s.1) ((S∞).closed s.2)

theorem square_one (s : Middle k) :
    dOne k (powerMiddle k p s) = formMap k p (dOne k s) := by
  rw [formMap_zero, dOne_apply]
  rw [show (powerMiddle k p s).2 = 0 from rfl, show (powerMiddle k p s).1 = (Sₓ).i₀ s.1 from rfl,
    map_zero, (Sₓ).closed, sub_zero]

def pullChain : total k ⟶ total k where
  τ₁ := ModuleCat.ofHom (powerPair k p)
  τ₂ := ModuleCat.ofHom (powerMiddle k p)
  τ₃ := ModuleCat.ofHom (formMap k p)
  comm₁₂ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (square_zero k p)
  comm₂₃ := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (square_one k p)

def ordinaryTwo : Second k →ₗ[k] Second k :=
  (LinearMap.range (dOne k)).mapQ _ (formMap k p) (by
    rintro _ ⟨s, rfl⟩
    exact ⟨powerMiddle k p s, square_one k p s⟩)

theorem ordinary_zero : ordinaryTwo k p = 0 := by
  apply LinearMap.ext
  intro x
  obtain ⟨s,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (formMap k p s) = (0 : Second k)
  rw [formMap_zero]
  rfl

def inverseTwo : SectionFirst k (-2) →ₗ[k] Second k :=
  (LinearMap.range (sectionDifference k (-2))).mapQ _ (Sₓ).i₁ (by
    rintro _ ⟨s, rfl⟩
    change (Sₓ).i₁ _ ∈ LinearMap.range (dOne k)
    rw [range_dOne, inverse_square]
    exact ⟨_, rfl⟩)

theorem inverse_dlog : (Sₓ).i₁ (dlog k) = dlog k := by
  have e : readLog k (dlog k) = 1 := by
    change overlapCoordinate k ((overlapCoordinate k).symm (T (-1))) * T 1 = _
    rw [LinearEquiv.apply_symm_apply, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero]
  apply (readLog k).injective
  change readLog k ((readLog k).symm (stretch k p (readLog k (dlog k)))) = _
  rw [LinearEquiv.apply_symm_apply, e, map_one]

theorem inverse_residue :
    degreeTwo k (inverseTwo k p (Submodule.Quotient.mk (dlog k))) = 1 := by
  change degreeTwo k (Submodule.Quotient.mk ((Sₓ).i₁ (dlog k))) = 1
  rw [inverse_dlog, degreeTwo_dlog]

/-- Inverse Cartier is the canonical identification of the two residue quotients.
The maps on representatives differ, but both preserve the residue. -/
theorem inverse_eq : inverseTwo k p =
    (Submodule.quotEquivOfEq _ _ (range_dOne k).symm).toLinearMap := by
  let e : SectionFirst k (-2) ≃ₗ[k] Second k :=
    Submodule.quotEquivOfEq _ _ (range_dOne k).symm
  let r := e.trans (degreeTwo k)
  let t : SectionFirst k (-2) := Submodule.Quotient.mk (dlog k)
  have h : r t = 1 := degreeTwo_dlog k
  have a : inverseTwo k p t = e t := (degreeTwo k).injective ((inverse_residue k p).trans h.symm)
  apply LinearMap.ext
  intro x
  have b : x = r x • t := r.injective (by rw [map_smul, h, smul_eq_mul, mul_one])
  change inverseTwo k p x = e x
  rw [b, map_smul, map_smul, a]

theorem inverse_residue_all (s : Intersection k) :
    degreeTwo k (inverseTwo k p (Submodule.Quotient.mk s)) = residue k s := by
  rw [inverse_eq]
  rfl

end
end GLC1.ProjectiveLine.Cartier.Relative
