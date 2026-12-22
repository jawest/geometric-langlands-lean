import GLCCosimplicialResolutionLimitComparison
import GLCSimplexEnoughInjectives
import GLCFirstQuadrantTotalFlip
import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

open CategoryTheory
open GLCCosimplicialResolutionBicomplex GLCCosimplicialResolutionCofaceComparison
open GLCCosimplicialResolutionLimitComparison GLCFirstQuadrantBottom
noncomputable section
universe u
namespace GLCCosimplicialRightDerivedLimit
variable {R : Type u} [CommRing R]

local notation "up" => ComplexShape.up ℕ
attribute [local instance] GLCAmitsurTotal.upNatSigns

local instance : EnoughInjectives (SimplexCategory ⥤ ModuleCat.{u} R) :=
  GLCSimplexCofreeCochains.enoughInjectives (A := R)

def homologyIso {D E : CochainComplex (ModuleCat.{u} R) ℕ}
    (f : D ⟶ E) (hf : QuasiIso f) (n : ℕ) : D.homology n ≅ E.homology n := by
  letI : QuasiIso f := hf
  letI : IsIso (HomologicalComplex.homologyMap f n) :=
    (quasiIsoAt_iff_isIso_homologyMap f n).mp inferInstance
  exact asIso (HomologicalComplex.homologyMap f n)

abbrev cofaceIntoTotal {X : SimplexCategory ⥤ ModuleCat.{u} R} (I : InjectiveResolution X) :=
  bottomMap (cofaceBottom I) ≫ (GLCFirstQuadrantTotalFlip.flipIso (resolutionBicomplex I)).hom

theorem cofaceIntoTotal_quasiIso {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) : QuasiIso (cofaceIntoTotal I) := by
  letI := coface_to_flipped_total I
  unfold cofaceIntoTotal
  infer_instance

theorem cofaceIntoTotal_f {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) (n : ℕ) :
    (cofaceIntoTotal I).f n = (cofaceAugmentation I).f n ≫
      (resolutionBicomplex I).ιTotal up 0 n n (Nat.zero_add n) := by
  change ((cofaceAugmentation I).f n ≫ (resolutionBicomplex I).flip.ιTotal up n 0 n rfl) ≫
    (GLCFirstQuadrantTotalFlip.flipIso (resolutionBicomplex I)).hom.f n = _
  rw [Category.assoc, GLCFirstQuadrantTotalFlip.flip_read]
  simp

abbrev bicomplexMap {X Y : SimplexCategory ⥤ ModuleCat.{u} R}
    {I : InjectiveResolution X} {J : InjectiveResolution Y}
    (f : I.cocomplex ⟶ J.cocomplex) :=
  ((alternating (R := R)).mapHomologicalComplex up).map f

theorem limitToTotal_natural {X Y : SimplexCategory ⥤ ModuleCat.{u} R}
    {I : InjectiveResolution X} {J : InjectiveResolution Y}
    (f : I.cocomplex ⟶ J.cocomplex) :
    bottomMap (limitBottom I) ≫ HomologicalComplex₂.total.map (bicomplexMap f) up =
      ((cosimplicialLim (R := R)).mapHomologicalComplex up).map f ≫
        bottomMap (limitBottom J) := by
  ext n : 1
  change ((limitBottom I).ι n ≫ (resolutionBicomplex I).ιTotal up n 0 n rfl) ≫ _ =
    (CategoryTheory.Limits.limMap (f.f n) ≫
      (CategoryTheory.Limits.limit.π (J.cocomplex.X n) (SimplexCategory.mk 0) ≫ _))
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc,
    ← Category.assoc, CategoryTheory.Limits.limMap_π]
  rfl

theorem cofaceToTotal_natural {X Y : SimplexCategory ⥤ ModuleCat.{u} R}
    {I : InjectiveResolution X} {J : InjectiveResolution Y}
    (a : X ⟶ Y) (f : I.cocomplex ⟶ J.cocomplex)
    (hf : I.ι.f 0 ≫ f.f 0 = a ≫ J.ι.f 0) :
    cofaceIntoTotal I ≫ HomologicalComplex₂.total.map (bicomplexMap f) up =
      (alternating (R := R)).map a ≫ cofaceIntoTotal J := by
  ext n : 1
  change (cofaceIntoTotal I).f n ≫ _ = ((alternating (R := R)).map a).f n ≫ (cofaceIntoTotal J).f n
  rw [cofaceIntoTotal_f, cofaceIntoTotal_f]
  rw [Category.assoc, HomologicalComplex₂.ιTotal_map, ← Category.assoc, ← Category.assoc]
  have h := HomologicalComplex.congr_hom
    (((alternating (R := R)).map_comp (I.ι.f 0) (f.f 0)).symm.trans
      ((congrArg (alternating (R := R)).map hf).trans
        ((alternating (R := R)).map_comp a (J.ι.f 0)))) n
  exact congrArg (fun w => w ≫ (resolutionBicomplex J).ιTotal up 0 n n (Nat.zero_add n)) h

/-- Actual ordinary right-derived limits of cosimplicial modules are computed
objectwise by the actual alternating coface complex. -/
def rightDerivedLimitIso {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) (n : ℕ) :
    ((cosimplicialLim (R := R)).rightDerived n).obj X ≅
      ((alternating (R := R)).obj X).homology n :=
  I.isoRightDerivedObj (cosimplicialLim (R := R)) n ≪≫
    homologyIso (bottomMap (limitBottom I)) (limit_to_total I) n ≪≫
    (homologyIso (cofaceIntoTotal I) (cofaceIntoTotal_quasiIso I) n).symm



abbrev H (n : ℕ) := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) up n

@[reassoc]
theorem comparison_post {X : SimplexCategory ⥤ ModuleCat.{u} R}
    (I : InjectiveResolution X) (n : ℕ) :
    (rightDerivedLimitIso I n).hom ≫ (H (R := R) n).map (cofaceIntoTotal I) =
      (I.isoRightDerivedObj (cosimplicialLim (R := R)) n).hom ≫
        (H (R := R) n).map (bottomMap (limitBottom I)) := by
  change _ ≫ (homologyIso (cofaceIntoTotal I) (cofaceIntoTotal_quasiIso I) n).hom = _
  simp [rightDerivedLimitIso]
  rfl

theorem comparison_natural {X Y : SimplexCategory ⥤ ModuleCat.{u} R} (a : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ) :
    ((cosimplicialLim (R := R)).rightDerived n).map a ≫ (rightDerivedLimitIso J n).hom =
      (rightDerivedLimitIso I n).hom ≫ (H (R := R) n).map ((alternating (R := R)).map a) := by
  let f := InjectiveResolution.desc a J I
  have hf := InjectiveResolution.desc_commutes_zero a J I
  have hl := congrArg (H (R := R) n).map (limitToTotal_natural f)
  have hc : (H (R := R) n).map (cofaceIntoTotal I) ≫
        (H (R := R) n).map (HomologicalComplex₂.total.map (bicomplexMap f) up) =
      (H (R := R) n).map ((alternating (R := R)).map a) ≫
        (H (R := R) n).map (cofaceIntoTotal J) := by
    rw [← Functor.map_comp, ← Functor.map_comp, cofaceToTotal_natural a f hf]
  simp only [Functor.map_comp] at hl
  letI : IsIso ((H (R := R) n).map (cofaceIntoTotal J)) :=
    inferInstanceAs (IsIso (homologyIso _ (cofaceIntoTotal_quasiIso J) n).hom)
  apply (cancel_mono ((H (R := R) n).map (cofaceIntoTotal J))).mp
  rw [Category.assoc, comparison_post, ← Category.assoc,
    InjectiveResolution.isoRightDerivedObj_hom_naturality a I J f hf,
    Category.assoc, Category.assoc, ← hc, comparison_post_assoc]
  change _ ≫ ((H (R := R) n).map (((cosimplicialLim (R := R)).mapHomologicalComplex up).map f) ≫ _) = _
  rw [← hl]

/-- Natural comparison of every actual Mathlib right-derived limit functor
with the corresponding actual alternating-coface homology functor. -/
def rightDerivedLimitNatIso (n : ℕ) :
    (cosimplicialLim (R := R)).rightDerived n ≅
      alternating (R := R) ⋙ H (R := R) n :=
  NatIso.ofComponents (fun X => rightDerivedLimitIso (injectiveResolution X) n)
    (fun a => comparison_natural a _ _ n)

end GLCCosimplicialRightDerivedLimit
