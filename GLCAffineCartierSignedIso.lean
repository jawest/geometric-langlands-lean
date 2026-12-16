import GLCAffineCartierTwistSquare
import GLCAffineCartierPatchIso

/-!
# Sheaf isomorphism between the signed twist and the universal form line

The equalizer in the zero-chart twist frame gives a cone over the Cartier
diagram in the dY frame. On the infinity chart the arrow is negated.
-/

open CategoryTheory Opposite AlgebraicGeometry
open GLCSchemeModulePullback
open GLC1.ProjectiveLine
open GLC1.ProjectiveLine.TwoChart (Side model chartMap)
namespace GLCAffineCartier.Signed
open GLCAffineCartier.Forms (atlas functions line omega projection projection_bijective changeFrame)
open Geometry
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable (k : Type u) [Field k]
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "t" => zeroMap k ≫ chartMap k Side.zero
local notation "H" => intersection k
local notation "a₀" => pullUnitIso (zeroMap k)
local notation "a₁" => pullUnitIso (infinityMap k)

private theorem form_square :
    IsPullback (projection k Side.zero) (projection k Side.infinity)
      (edge j₀ (zeroMap k) t rfl ≫ (push t).map (changeFrame k).hom)
      (edge j₁ (infinityMap k) t (H).w.symm) := by
  unfold edge
  rw [boundary_post]
  exact square H (a₀ ≪≫ changeFrame k) a₁

private theorem cone :
    ∃ m : canonical k ⟶ omega k,
      m ≫ projection k Side.zero = first k ∧ m ≫ projection k Side.infinity = -second k := by
  have h := overlap_equation k
  rw [Category.assoc] at h
  let r := form_square k
  exact ⟨r.lift _ _ h, r.lift_fst _ _ h, r.lift_snd _ _ h⟩

def comparison : canonical k ⟶ omega k := (cone k).choose

theorem first_projection :
    comparison k ≫ projection k Side.zero =
      Equalizer.left k (-2) ≫ (push j₀).map (frame k).hom :=
  (cone k).choose_spec.1

theorem second_projection :
    comparison k ≫ projection k Side.infinity =
      Equalizer.right k (-2) ≫ (push j₁).map (-frame k).hom := by
  change _ = Equalizer.right k (-2) ≫ (push j₁).map (-(frame k).hom)
  rw [push_neg, Preadditive.comp_neg]
  exact (cone k).choose_spec.2

theorem comparison_isIso : IsIso (comparison k) := by
  apply patch_iso (atlas k)
  rintro U ⟨s, hs⟩
  apply bijective_of_projection _ _ U (projection_bijective k s U hs)
  cases s
  · rw [first_projection]
    exact bijective_post _ ((push j₀).mapIso (frame k)) U (Charts.left_bijective k (-2) U hs)
  · rw [second_projection]
    exact bijective_post _ ((push j₁).mapIso (-frame k)) U (Charts.right_bijective k (-2) U hs)

def canonicalIso : canonical k ≅ omega k :=
  haveI := comparison_isIso k
  asIso (comparison k)

end
end GLCAffineCartier.Signed
