import GLCCosimplicialResolutionCofaceComparison
import GLCSimplexInjectiveAcyclic

open CategoryTheory CategoryTheory.Limits Simplicial
open GLCCosimplicialLimit GLCCosimplicialResolutionBicomplex GLCFirstQuadrantBottom
noncomputable section
universe u
namespace GLCCosimplicialResolutionLimitComparison
variable {R : Type u} [CommRing R]

local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

abbrev cosimplicialLim : (SimplexCategory ⥤ ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  lim

instance limitAdditive : (cosimplicialLim (R := R)).Additive where
  map_add := by
    intros X Y f g
    apply limit.hom_ext
    intro j
    simp only [cosimplicialLim, lim_map, limMap_π, Preadditive.add_comp]
    change limit.π X j ≫ (f.app j + g.app j) = _
    rw [Preadditive.comp_add]

def resolutionLimit {X : SimplexCategory ⥤ ModuleCat.{u} R} (I : InjectiveResolution X) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  ((cosimplicialLim (R := R)).mapHomologicalComplex up).obj I.cocomplex

theorem limπ_closed (Y : SimplexCategory ⥤ ModuleCat.{u} R) :
    limit.π Y ⦋0⦌ ≫ ((alternating (R := R)).obj Y).d 0 1 = 0 := by
  have hzero : ((alternating (R := R)).obj Y).d 0 1 = d₀ Y - d₁ Y :=
    alternating_zero (C := ModuleCat.{u} R) Y
  rw [hzero, Preadditive.comp_sub]
  exact sub_eq_zero.mpr
    ((limit.w Y (SimplexCategory.δ (n := 0) 0)).trans
      (limit.w Y (SimplexCategory.δ (n := 0) 1)).symm)

def limπ_kernel (Y : SimplexCategory ⥤ ModuleCat.{u} R) :
    IsLimit (KernelFork.ofι (limit.π Y ⦋0⦌) (limπ_closed Y)) := by
  refine Fork.IsLimit.mk' _ (fun s => ?_)
  have h : s.ι ≫ ((alternating (R := R)).obj Y).d 0 1 = 0 := s.condition.trans (by simp)
  have hzero : ((alternating (R := R)).obj Y).d 0 1 = d₀ Y - d₁ Y :=
    alternating_zero (C := ModuleCat.{u} R) Y
  have hsub : s.ι ≫ (d₀ Y - d₁ Y) = 0 :=
    (congrArg (fun k => s.ι ≫ k) hzero).symm.trans h
  rw [Preadditive.comp_sub, sub_eq_zero] at hsub
  refine ⟨limit.lift Y (coneOf s.ι hsub), ?_, ?_⟩
  · change limit.lift Y (coneOf s.ι hsub) ≫ limit.π Y ⦋0⦌ = s.ι
    rw [limit.lift_π, coneOf_app_zero]
  · intro g hg
    change g ≫ limit.π Y ⦋0⦌ = s.ι at hg
    apply limit.hom_ext (F := Y)
    intro j
    rw [limit.lift_π]
    have hj := limit.w Y (vertex j 0)
    rw [← hj, ← Category.assoc, hg]
    rfl

def limitBottom {X : SimplexCategory ⥤ ModuleCat.{u} R} (I : InjectiveResolution X) :
    Bottom (resolutionBicomplex I) (resolutionLimit I) where
  ι n := limit.π (I.cocomplex.X n) ⦋0⦌
  closed n := limπ_closed _
  universal n := limπ_kernel _
  comm n := by
    change limit.π (I.cocomplex.X n) ⦋0⦌ ≫ (I.cocomplex.d n (n+1)).app ⦋0⦌ =
      limMap (I.cocomplex.d n (n+1)) ≫ limit.π (I.cocomplex.X (n+1)) ⦋0⦌
    rw [limMap_π]

/-- The cochain complex of ordinary limits of injective terms maps
quasi-isomorphically to the actual signed total. -/
theorem limit_to_total {X : SimplexCategory ⥤ ModuleCat.{u} R} (I : InjectiveResolution X) :
    QuasiIso (bottomMap (limitBottom I)) := by
  apply bottomMap_quasiIso
  intro n p
  exact GLCSimplexCofreeCochains.injective_exact_succ (I.cocomplex.X n) p

end GLCCosimplicialResolutionLimitComparison
