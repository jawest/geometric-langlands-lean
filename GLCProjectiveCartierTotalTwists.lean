import GLCProjectiveCartierTotalOpen

/-! Identify the two Čech rows of twists with the project's chart and Laurent section differences. -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
namespace GLC1.ProjectiveLine.Cartier.Pushed
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 160000
open TwoChart
variable (k : Type u) [Field k]
local notation "Z" => model k

open Equalizer
open scoped Cech
variable (z : ℤ)
local notation "T" => sheaf k z

def pairIso : C₀ k T ≃ₗ[k] DeRham.Pairs k :=
  (LinearEquiv.ofBijective (act (left k z) _) (Charts.left_bijective k z _ le_rfl)
    |>.trans (chartRes k Side.zero).symm).prodCongr
  (LinearEquiv.ofBijective (act (right k z) _) (Charts.right_bijective k z _ le_rfl)
    |>.trans (chartRes k Side.infinity).symm)

def overlapIso : C₁ k T ≃ₗ[k] Cech.Intersection k :=
  (LinearEquiv.ofBijective (edge (left k z)) (Charts.left_bijective k z _ inf_le_left)).trans
    ((LinearEquiv.ofBijective (edge (fromZero k))
      (Charts.fromZero_bijective_on_infinity k _ inf_le_right)).trans (meetRes k).symm)

theorem pair_left (x : C₀ k T) :
    res (chartPush k Side.zero) le_top (pairIso k z x).1 =
      act (left k z) (chart k Side.zero) x.1 :=
  (chartRes k Side.zero).apply_symm_apply _

theorem pair_right (x : C₀ k T) :
    res (chartPush k Side.infinity) le_top (pairIso k z x).2 =
      act (right k z) (chart k Side.infinity) x.2 :=
  (chartRes k Side.infinity).apply_symm_apply _

theorem compare (x : C₀ k T) :
    overlapIso k z (δ T x) = Cech.sectionDifference k z (pairIso k z x) := by
  apply (meetRes k).injective
  refine ((meetRes k).apply_symm_apply _).trans ?_
  change edge (left k z ≫ fromZero k) (res T inf_le_left x.1 - res T inf_le_right x.2) =
    res (overlapPush k) le_top
      (act (fromZero k) ⊤ (pairIso k z x).1 - act (fromInfinity k z) ⊤ (pairIso k z x).2)
  rw [map_sub, map_sub, ← natural, ← natural,
    ← res_res _ (show meet k ≤ chart k Side.zero from inf_le_left) (pairIso k z x).1,
    ← res_res _ (show meet k ≤ chart k Side.infinity from inf_le_right) (pairIso k z x).2,
    pair_left, pair_right, ← natural, ← natural]
  exact congrArg₂ (· - ·) rfl (compatible k z (meet k) _)

end
end GLC1.ProjectiveLine.Cartier.Pushed
