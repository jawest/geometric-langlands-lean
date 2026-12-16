import GLCOperatorOverlap

/-!
# The fixed-order module sheaf on the two-chart projective line

The pullback of the boundary maps imposes equality on the intersection.
After evaluation on an open inside either chart the other boundary is
invertible, so projection recovers the operator module on the chosen chart.
-/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open GLCSchemeModulePullback GLCSchemeModuleComposition
open GLC1.ProjectiveLine GLC1.ProjectiveLine.TwoChart GLC1.ProjectiveLine.Twist
open GLC1.ProjectiveLine.Equalizer GLC1.ProjectiveLine.Charts
namespace GLCOperatorSheaf
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

variable (k : Type u) [Field k] (n : ℕ)

private theorem boundary_bijective {Z W : Scheme.{u}} (j : line k ⟶ Z)
    (p : W ⟶ line k) [IsOpenImmersion p] (i : W ⟶ Z) (h : p ≫ j = i)
    {N : W.Modules} (t : (pull p).obj (level k n) ≅ N)
    (U : Z.Opens) (hu : j ⁻¹ᵁ U ≤ p.opensRange) :
    Function.Bijective ((boundary j p i h (level k n) N t.hom).val.app (op U)) := by
  subst i
  let d := (frameIso p n).symm ≪≫ t
  have he : (schemeAdj p).homEquiv _ _ t.hom =
      toFrame p n ≫ (push p).map d.hom := by
    rw [← frameIso_adjoint, ← Adjunction.homEquiv_naturality_right]
    simp [d]
    rfl
  unfold boundary
  rw [he]
  exact (ConcreteCategory.bijective_of_isIso
    ((SheafOfModules.evaluation.{u} W.ringCatSheaf (op (p ⁻¹ᵁ j ⁻¹ᵁ U))).mapIso d).hom).comp
    (toFrame_bijective p n _ hu)

local notation "Y₀" => model k
local notation "j₀" => chartMap k Side.zero
local notation "j₁" => chartMap k Side.infinity
local notation "p₀" => projection k Side.zero
local notation "p₁" => projection k Side.infinity
local notation "ι₀" => Equalizer.inclusion k

def zeroBoundary : (push j₀).obj (level k n) ⟶ (push ι₀).obj ((pull p₀).obj (level k n)) :=
  boundary j₀ p₀ ι₀ rfl (level k n) ((pull p₀).obj (level k n)) (𝟙 _)

variable [CharZero k]

def infinityBoundary : (push j₁).obj (level k n) ⟶ (push ι₀).obj ((pull p₀).obj (level k n)) :=
  boundary j₁ p₁ ι₀ (intersection k).w.symm (level k n) ((pull p₀).obj (level k n)) (inversionIso k n).hom

/-- Matching pairs in the category of sheaves of modules on the glued scheme. -/
def projectiveLevel : (Y₀).Modules := pullback (zeroBoundary k n) (infinityBoundary k n)

def zeroProjection : projectiveLevel k n ⟶ (push j₀).obj (level k n) :=
  pullback.fst (zeroBoundary k n) (infinityBoundary k n)

def infinityProjection : projectiveLevel k n ⟶ (push j₁).obj (level k n) :=
  pullback.snd (zeroBoundary k n) (infinityBoundary k n)

theorem matching : IsPullback (zeroProjection k n) (infinityProjection k n)
    (zeroBoundary k n) (infinityBoundary k n) := IsPullback.of_hasPullback _ _

theorem zeroProjection_bijective (U : (Y₀).Opens) (hu : U ≤ (j₀).opensRange) :
    Function.Bijective ((zeroProjection k n).val.app (op U)) := by
  have hr : (p₁).opensRange = j₁ ⁻¹ᵁ (j₀).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom (pullback.snd j₀ j₁)).trans
      (IsOpenImmersion.opensRange_pullback_snd_of_left j₀ j₁)
  let F := SheafOfModules.evaluation.{u} (Y₀).ringCatSheaf (op U) ⋙ forget _
  letI : IsIso (F.map (infinityBoundary k n)) := (isIso_iff_bijective _).mpr
    (boundary_bijective k n j₁ p₁ ι₀ (intersection k).w.symm (inversionIso k n) U
      (((j₁).preimage_le_preimage_of_le hu).trans hr.ge))
  exact (isIso_iff_bijective _).mp (((matching k n).map F).isIso_fst_of_isIso)

theorem infinityProjection_bijective (U : (Y₀).Opens) (hu : U ≤ (j₁).opensRange) :
    Function.Bijective ((infinityProjection k n).val.app (op U)) := by
  have hr : (p₀).opensRange = j₀ ⁻¹ᵁ (j₁).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom (pullback.fst j₀ j₁)).trans
      (IsOpenImmersion.opensRange_pullback_fst_of_right j₁ j₀)
  let F := SheafOfModules.evaluation.{u} (Y₀).ringCatSheaf (op U) ⋙ forget _
  letI : IsIso (F.map (zeroBoundary k n)) := (isIso_iff_bijective _).mpr
    (boundary_bijective k n j₀ p₀ ι₀ rfl (Iso.refl ((pull p₀).obj (level k n))) U
      (((j₀).preimage_le_preimage_of_le hu).trans hr.ge))
  exact (isIso_iff_bijective _).mp (((matching k n).map F).isIso_snd_of_isIso)

def zeroChart : (pull j₀).obj (projectiveLevel k n) ≅ level k n :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j₀ (zeroProjection k n)
    (zeroProjection_bijective k n)
  asIso (((schemeAdj j₀).homEquiv _ _).symm (zeroProjection k n))

def infinityChart : (pull j₁).obj (projectiveLevel k n) ≅ level k n :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j₁ (infinityProjection k n)
    (infinityProjection_bijective k n)
  asIso (((schemeAdj j₁).homEquiv _ _).symm (infinityProjection k n))

/-- Comparing the chart identifications recovers exactly the conjugation map. -/
theorem projective_transition :
    (onOverlap j₁ p₁ ι₀ (intersection k).w.symm (infinityChart k n)).inv ≫
      (onOverlap j₀ p₀ ι₀ rfl (zeroChart k n)).hom = (inversionIso k n).hom := by
  rw [Iso.inv_comp_eq]
  apply ((schemeAdj ι₀).homEquiv _ _).injective
  have h := onOverlap_adjoint j₀ p₀ ι₀ rfl (zeroChart k n) (𝟙 ((pull p₀).obj (level k n)))
  rw [Category.comp_id] at h
  rw [h, onOverlap_adjoint]
  have hz : (schemeAdj j₀).homEquiv _ _ (zeroChart k n).hom = zeroProjection k n :=
    Equiv.apply_symm_apply _ _
  have hi : (schemeAdj j₁).homEquiv _ _ (infinityChart k n).hom = infinityProjection k n :=
    Equiv.apply_symm_apply _ _
  rw [hz, hi]
  exact (matching k n).w

end
end GLCOperatorSheaf
