import GLCProjectiveRelativeGlue
import GLCProjectiveRelativeCover

/-! The coefficient projection and the original structure map exhibit the split line as the actual base change. -/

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
local notation "σ" => Spec.map (CommRingCat.ofHom φ)
local notation "a₀" => Spec.map (CommRingCat.ofHom (mapRingHom φ))
local notation "ι" i => chartMap k i

private theorem cartesian {S B : Scheme.{u}} (l : S ⟶ B) [IsOpenImmersion l]
    (a : S ⟶ S) (F : B ⟶ B) (e : l ≫ F = a ≫ l)
    (h : F ⁻¹ᵁ l.opensRange = l.opensRange) : IsPullback l a F l := by
  have hr : Set.range (pullback.fst F l).base = Set.range l.base :=
    congrArg (fun U : B.Opens => U.1)
      ((IsOpenImmersion.opensRange_pullback_fst_of_right l F).trans h)
  let t := IsOpenImmersion.isoOfRangeEq (pullback.fst F l) l hr
  have ht : t.hom ≫ l = pullback.fst F l := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine (IsPullback.of_hasPullback F l).of_iso t (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [ht]) ?_ (by simp) (by simp)
  simp only [Iso.refl_hom, Category.comp_id]
  rw [← cancel_mono l, Category.assoc, ← e, ← Category.assoc, ht, pullback.condition]


theorem chart_cartesian (i : Side.{u}) :
    IsPullback (ι i) a₀ (coefficients k φ) (ι i) :=
  cartesian _ _ _ (chart_coefficients k φ i) (preimage k φ i)

theorem base_change :
    IsPullback (coefficients k φ) (base k) (base k) σ := by
  apply cover_pullback _ _ _ _ (over_base k φ) (cover k)
  intro i
  refine ⟨A, ι i, a₀, chart_cartesian k φ i, ?_⟩
  rw [cover_map, chartMap_base]
  exact affine_square k φ

def split : Z ≅ pullback (base k) σ := (base_change k φ).isoPullback

theorem split_first : (split k φ).hom ≫ pullback.fst _ _ = coefficients k φ :=
  (base_change k φ).isoPullback_hom_fst

theorem split_second : (split k φ).hom ≫ pullback.snd _ _ = base k :=
  (base_change k φ).isoPullback_hom_snd

end
end GLC1.ProjectiveLine.Cartier.Relative
