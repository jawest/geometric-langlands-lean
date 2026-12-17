import GLCProjectiveRelativeResidue

/-! The signed chain map on the previously checked complexes of sections. Its top component is zero. -/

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

theorem preserves_constants (a : k) :
    powerPair k p (diagonal k a) = diagonal k a := by
  have h (i : Side.{u}) :
      (onChart k p i).i₀ ((chartCoord k i).symm (C a)) = (chartCoord k i).symm (C a) := by
    apply (chartCoord k i).injective
    rw [chart_function, LinearEquiv.apply_symm_apply, expand_C]
  exact Prod.ext (h .zero) (h .infinity)

omit [NeZero p] in
theorem signed_chart (i : Side.{u}) (ω : Chart k i) :
    frame k i (pullForm k (expand k p) ((frame k i).symm (chartCoord k i ω))) =
      chartCoord k i ((0 : Chart k i →ₗ[k] Chart k i) ω) := by
  rw [chart_zero, map_zero, LinearMap.zero_apply, map_zero]

open Augmentation
local notation "W" => window (ShortComplex.map (DeRham.total k) (forgetK k))
local notation "Γ₀" => Original.gammaLine k

def signedMap : W ⟶ W :=
  chain ((forgetK k).mapShortComplex.map (pullChain k p))

theorem last_zero : (signedMap k p).f 2 = 0 := by
  apply ConcreteCategory.hom_ext
  exact fun s => formMap_zero k p s

def onSections :
    (Γ₀).obj (Original.replacement k p) ⟶ (Γ₀).obj (resolved k p) :=
  (Original.signedChain k p).hom ≫ signedMap k p ≫ (deRhamIso k p).inv

theorem section_square :
    onSections k p ≫ (deRhamIso k p).hom =
      (Original.signedChain k p).hom ≫ signedMap k p := by
  rw [onSections, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem section_last_zero : (onSections k p).f 2 = 0 := by
  rw [onSections, HomologicalComplex.comp_f, HomologicalComplex.comp_f, last_zero,
    Limits.zero_comp, Limits.comp_zero]

end
end GLC1.ProjectiveLine.Cartier.Relative
