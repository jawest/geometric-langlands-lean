import GLCProjectiveRelativeChart

/-! The coefficient map fixes both Laurent coordinates X and X⁻¹, so the two endomorphisms are compatible with inversion. -/

open CategoryTheory CategoryTheory.Limits Opposite
namespace GLC1.ProjectiveLine.Cartier.Relative
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000

open AlgebraicGeometry Polynomial TwoChart Sections
variable (k : Type u) [Field k] (φ : k →+* k)
local notation "Z" => model k
local notation "A" => Spec (CommRingCat.of k[X])
local notation "S" => Spec (CommRingCat.of k)
local notation "σ" => Spec.map (CommRingCat.ofHom φ)
local notation "a₀" => Spec.map (CommRingCat.ofHom (mapRingHom φ))
local notation "ι" i => chartMap k i
local notation "L₀" => LaurentPolynomial k
local notation "j" i => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Forms.chartRing k i)))
open LaurentPolynomial (T)

def coordinateUnit : (L₀)ˣ :=
  ⟨T 1, T (-1), by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

def laurent : L₀ →+* L₀ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp φ) (coordinateUnit k)

theorem laurent_C (x : k) :
    laurent k φ (LaurentPolynomial.C x) = LaurentPolynomial.C (φ x) :=
  LaurentPolynomial.eval₂_C _ _ _

theorem laurent_X : laurent k φ (T 1) = T 1 := by
  rw [laurent, LaurentPolynomial.eval₂_T, zpow_one]
  rfl

theorem laurent_inverse : laurent k φ (T (-1)) = T (-1) := by
  rw [laurent, LaurentPolynomial.eval₂_T, zpow_neg, zpow_one]
  rfl

theorem commute (i : Side.{u}) :
    (Forms.chartRing k i).toRingHom.comp (mapRingHom φ) =
      (laurent k φ).comp (Forms.chartRing k i).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro x
    change Forms.chartRing k i ((C x).map φ) = laurent k φ (Forms.chartRing k i (C x))
    rw [map_C]
    cases i <;> simp only [Forms.chartRing, AlgHom.comp_apply, toLaurentAlg_apply,
      toLaurent_C, AlgEquiv.coe_algHom, LaurentPolynomial.invert_C, laurent_C]
  · change Forms.chartRing k i (X.map φ) = laurent k φ (Forms.chartRing k i X)
    rw [map_X]
    cases i <;> simp only [Forms.chartRing, AlgHom.comp_apply, toLaurentAlg_apply,
      toLaurent_X, AlgEquiv.coe_algHom, LaurentPolynomial.invert_T, laurent_X, laurent_inverse]

theorem chart_coeff (i : Side.{u}) :
    (j i) ≫ a₀ = Spec.map (CommRingCat.ofHom (laurent k φ)) ≫ (j i) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (commute k φ i))

end
end GLC1.ProjectiveLine.Cartier.Relative
