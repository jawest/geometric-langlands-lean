import GLCSpectralGammaExact
import Mathlib.Algebra.Exact

/-! # The five-term sequence of homology maps for the strict localization triangle -/

open CategoryTheory
open scoped Polynomial TensorProduct
open LaurentPolynomial
namespace GLCSpectral.Koszul.Telescope
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 800000
variable {k : Type u} [Field k] {V W : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {i : ℤ}

open HomologicalComplex

variable {U : Type u} [AddCommGroup U] [Module k U]
  {A : Data k V} {B : Data k W} {C : Data k U}

abbrev onH (f : Morph A B) (i : ℤ) : H A i →ₗ[k] H B i :=
  (homologyMap (induced f) i).hom

theorem exact_onH (f : Morph A B) (g : Morph B C)
    (h : ∀ z : Z B i, cls C (mapZ g z) = 0 ↔
      ∃ w : Z A i, cls B (mapZ f w) = cls B z) :
    Function.Exact (onH f i) (onH g i) := by
  intro y
  obtain ⟨z,rfl⟩ := cls_surjective B i y
  change (homologyMap (induced g) i).hom (cls B z) = 0 ↔ _
  rw [cls_map,h]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨cls A w,(cls_map f w).trans hw⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := cls_surjective A i x
    exact ⟨w,(cls_map f w).symm.trans hx⟩

/-- M[−1] → L(M)[−1] → Γ(M) → M → L(M), exact at each interior term on Hⁱ. -/
theorem localization_exact (C : Data k V) (j : ℤ) :
    Function.Exact (onH (downMap (eta C)) j) (onH (enterFiber (eta C)) j) ∧
    Function.Exact (onH (enterFiber (eta C)) j) (onH (counit C) j) ∧
    Function.Exact (onH (counit C) j) (onH (eta C) j) :=
  ⟨exact_onH _ _ (exact_at_shift (eta C)),exact_onH _ _ (exact_at_fiber (eta C)),
    exact_onH _ _ (exact_at_source (eta C))⟩

theorem support_power (C : Data k V) (j : ℤ) (a : H (supportFiber C) j) :
    ∃ n : ℕ, powerH (supportFiber C) n a = 0 :=
  (torsion_iff _).mp (canonical_torsion C) j a

end
end GLCSpectral.Koszul.Telescope
