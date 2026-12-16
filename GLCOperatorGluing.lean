import GLCOperatorOverlap

/-!
# The fixed-order module sheaf on the two-chart projective line

The pullback of the boundary maps imposes equality on the intersection.
After evaluation on an open inside either chart the other boundary is
invertible, so projection recovers the operator module on the chosen chart. The overlap isomorphism is
a parameter, defaulting to untwisted inversion.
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

def infinityBoundary
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    (push j₁).obj (level k n) ⟶ (push ι₀).obj ((pull p₀).obj (level k n)) :=
  boundary j₁ p₁ ι₀ (intersection k).w.symm (level k n) ((pull p₀).obj (level k n)) e.hom

/-- Matching pairs in the category of sheaves of modules on the glued scheme. -/
def projectiveLevel
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    (Y₀).Modules :=
  pullback (zeroBoundary k n) (infinityBoundary k n e)

def zeroProjection
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    projectiveLevel k n e ⟶ (push j₀).obj (level k n) :=
  pullback.fst (zeroBoundary k n) (infinityBoundary k n e)

def infinityProjection
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    projectiveLevel k n e ⟶ (push j₁).obj (level k n) :=
  pullback.snd (zeroBoundary k n) (infinityBoundary k n e)

theorem matching
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    IsPullback (zeroProjection k n e) (infinityProjection k n e)
    (zeroBoundary k n) (infinityBoundary k n e) := IsPullback.of_hasPullback _ _

theorem zeroProjection_bijective
    (U : (Y₀).Opens) (hu : U ≤ (j₀).opensRange)
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    Function.Bijective ((zeroProjection k n e).val.app (op U)) := by
  have hr : (p₁).opensRange = j₁ ⁻¹ᵁ (j₀).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom (pullback.snd j₀ j₁)).trans
      (IsOpenImmersion.opensRange_pullback_snd_of_left j₀ j₁)
  let F := SheafOfModules.evaluation.{u} (Y₀).ringCatSheaf (op U) ⋙ forget _
  letI : IsIso (F.map (infinityBoundary k n e)) := (isIso_iff_bijective _).mpr
    (boundary_bijective k n j₁ p₁ ι₀ (intersection k).w.symm e U
      (((j₁).preimage_le_preimage_of_le hu).trans hr.ge))
  exact (isIso_iff_bijective _).mp (((matching k n e).map F).isIso_fst_of_isIso)

theorem infinityProjection_bijective
    (U : (Y₀).Opens) (hu : U ≤ (j₁).opensRange)
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    Function.Bijective ((infinityProjection k n e).val.app (op U)) := by
  have hr : (p₀).opensRange = j₀ ⁻¹ᵁ (j₁).opensRange :=
    (Scheme.Hom.opensRange_comp_of_isIso (overlapIso k).hom (pullback.fst j₀ j₁)).trans
      (IsOpenImmersion.opensRange_pullback_fst_of_right j₁ j₀)
  let F := SheafOfModules.evaluation.{u} (Y₀).ringCatSheaf (op U) ⋙ forget _
  letI : IsIso (F.map (zeroBoundary k n)) := (isIso_iff_bijective _).mpr
    (boundary_bijective k n j₀ p₀ ι₀ rfl (Iso.refl ((pull p₀).obj (level k n))) U
      (((j₀).preimage_le_preimage_of_le hu).trans hr.ge))
  exact (isIso_iff_bijective _).mp (((matching k n e).map F).isIso_snd_of_isIso)

def zeroChart
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    (pull j₀).obj (projectiveLevel k n e) ≅ level k n :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j₀ (zeroProjection k n e)
    (fun U h => zeroProjection_bijective k n U h e)
  asIso (((schemeAdj j₀).homEquiv _ _).symm (zeroProjection k n e))

def infinityChart
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    (pull j₁).obj (projectiveLevel k n e) ≅ level k n :=
  haveI := GLCOpenModuleCriterion.isIso_adjoint j₁ (infinityProjection k n e)
    (fun U h => infinityProjection_bijective k n U h e)
  asIso (((schemeAdj j₁).homEquiv _ _).symm (infinityProjection k n e))

/-- Comparing the chart identifications recovers the supplied overlap map. -/
theorem projective_transition
    (e : (pull p₁).obj (level k n) ≅ (pull p₀).obj (level k n) := inversionIso k n) :
    (onOverlap j₁ p₁ ι₀ (intersection k).w.symm (infinityChart k n e)).inv ≫
      (onOverlap j₀ p₀ ι₀ rfl (zeroChart k n e)).hom = e.hom := by
  rw [Iso.inv_comp_eq]
  apply ((schemeAdj ι₀).homEquiv _ _).injective
  have h := onOverlap_adjoint j₀ p₀ ι₀ rfl (zeroChart k n e) (𝟙 ((pull p₀).obj (level k n)))
  rw [Category.comp_id] at h
  rw [h, onOverlap_adjoint]
  have hz : (schemeAdj j₀).homEquiv _ _ (zeroChart k n e).hom = zeroProjection k n e :=
    Equiv.apply_symm_apply _ _
  have hi : (schemeAdj j₁).homEquiv _ _ (infinityChart k n e).hom = infinityProjection k n e :=
    Equiv.apply_symm_apply _ _
  rw [hz, hi]
  exact (matching k n e).w

end
end GLCOperatorSheaf
