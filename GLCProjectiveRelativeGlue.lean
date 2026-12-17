import GLCProjectiveRelativeOverlap
import GLCProjectiveCartierFreeCover

/-! Glue coefficient change on the two affine charts. The coordinate remains fixed, so each chart is its own inverse image. -/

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

local notation "b₀" => Spec.map (CommRingCat.ofHom (laurent k φ))
local notation "l₀" => (j Side.zero) ≫ ι Side.zero

private theorem agree :
    pullback.fst (ι Side.zero) (ι Side.infinity) ≫ a₀ ≫ (ι Side.zero) =
      pullback.snd _ _ ≫ a₀ ≫ (ι Side.infinity) := by
  rw [← cancel_epi (Global.laurentSquare k).isoPullback.hom,
    IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
    ← Category.assoc, chart_coeff, ← Category.assoc (j Side.infinity), chart_coeff,
    Category.assoc, Category.assoc, (Global.laurentSquare k).w]

private theorem compatible (i i' : Side.{u}) :
    pullback.fst (ι i) (ι i') ≫ a₀ ≫ (ι i) =
      pullback.snd _ _ ≫ a₀ ≫ (ι i') := by
  by_cases h : i = i'
  · subst i'
    rw [show pullback.fst (ι i) (ι i) = pullback.snd _ _ from
      (cancel_mono _).mp pullback.condition]
  cases i <;> cases i'
  · exact (h rfl).elim
  · exact agree k φ
  · rw [← cancel_epi (pullbackSymmetry (ι Side.zero) (ι Side.infinity)).hom,
      pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc]
    exact (agree k φ).symm
  · exact (h rfl).elim

def coefficients : Z ⟶ Z :=
  (cover k).glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k φ)

theorem chart_coefficients (i : Side.{u}) : (ι i) ≫ coefficients k φ = a₀ ≫ (ι i) :=
  (cover k).ι_glueMorphisms (fun i => a₀ ≫ (ι i)) (compatible k φ) i

theorem common_coefficients : (l₀) ≫ coefficients k φ = b₀ ≫ (l₀) := by
  rw [Category.assoc, chart_coefficients, ← Category.assoc, chart_coeff, Category.assoc]


theorem over_base : coefficients k φ ≫ base k = base k ≫ σ := by
  apply (cover k).hom_ext
  intro i
  rw [cover_map, ← Category.assoc, chart_coefficients, Category.assoc, chartMap_base,
    ← Category.assoc, chartMap_base]
  exact (affine_square k φ).w

theorem punctured_preimage : a₀ ⁻¹ᵁ Overlap.punctured k = Overlap.punctured k := by
  refine (Direct.basic (mapRingHom φ) X).trans ?_
  change PrimeSpectrum.basicOpen (X.map φ) = _
  rw [map_X]

theorem preimage (i : Side.{u}) :
    coefficients k φ ⁻¹ᵁ (ι i).opensRange = (ι i).opensRange := by
  ext x
  obtain ⟨s, y, rfl⟩ := chartMap_cover k x
  change y ∈ ((ι s) ≫ coefficients k φ) ⁻¹ᵁ (ι i).opensRange ↔
    y ∈ (ι s) ⁻¹ᵁ (ι i).opensRange
  rw [chart_coefficients]
  by_cases h : s = i
  · subst s
    exact iff_of_true ⟨(a₀).base y, rfl⟩ ⟨y, rfl⟩
  change y ∈ a₀ ⁻¹ᵁ ((ι s) ⁻¹ᵁ (ι i).opensRange) ↔ _
  cases s <;> cases i
  · exact (h rfl).elim
  · rw [PowerCover.zero_inter, punctured_preimage]
  · rw [PowerCover.infinity_inter, punctured_preimage]
  · exact (h rfl).elim

end
end GLC1.ProjectiveLine.Cartier.Relative
