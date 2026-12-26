import GLCAmitsurWindowTest
import GLCAmitsurRefineIso

/-! Odd-origin regression on an integral line, retaining the sharp nonsplit cutoff test. -/
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex.HomComplex
open GLCAmitsurRoof GLCFoundations GLCAmitsurDG GLCAmitsurWord
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 250000
set_option synthInstance.maxHeartbeats 180000
open GLCAmitsurWindow GLCAmitsurLong
namespace GLCAmitsurRefine
variable {A : Type u} [CommRing A]
variable {X Y U V : ZCh A}

open GLCAmitsurEfface (cover integral_flat)
open GLCAmitsurRoofTest (target line line_projective)
open GLCAmitsurShift (slots)

abbrev arrow : line ⟶ line := 0
abbrev pair := P arrow

theorem bottom : pair.IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact isZero_double_X arrow r01 i (by omega) (by omega)

theorem topBound : pair.IsStrictlyLE 1 := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  exact isZero_double_X arrow r01 i (by omega) (by omega)

theorem projectives (i : ℤ) : Projective (pair.X i) := by
  by_cases h : i = 0
  · subst i; exact Projective.of_iso (e₀ arrow).symm line_projective
  by_cases t : i = 1
  · subst i; exact Projective.of_iso (e₁ arrow).symm line_projective
  exact (isZero_double_X arrow r01 i h t).projective

attribute [local instance] bottom topBound below integral_flat

def unitSlot : slots arrow target :=
  ⟨(singleObjXSelf (ComplexShape.up ℤ) 0 line).inv, by
    constructor
    · exact zero_comp
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 line 1 (by decide)).eq_of_tgt _ _⟩

theorem opposite : unitSlot ≠ -unitSlot := by
  intro h
  let e := singleObjXSelf (ComplexShape.up ℤ) 0 line
  have t : e.inv = -e.inv := congrArg Subtype.val h
  have r := congrArg (fun z => z ≫ e.hom) t
  dsimp only at r
  rw [Preadditive.neg_comp,e.inv_hom_id] at r
  have c := ConcreteCategory.congr_hom r (1:ℤ)
  exact (by decide : (1:ℤ) ≠ -1) c

attribute [local instance 2000] ModuleCat.instLinear ModuleCat.isModule
abbrev H := (linearHomComplex ℤ pair target).homology (-1)
def coordinates : H ≃+ slots arrow target :=
  (normal (linearHomComplex ℤ pair target) 1).symm.toLinearEquiv.toAddEquiv.trans
    (GLCAmitsurUnsplit.base_coordinates arrow target).toAddEquiv

def signMap := action (𝟙 pair) (-𝟙 target)

theorem sign_twice (X Y : ZCh A) :
    action (𝟙 X) (-𝟙 Y) ≫ action (𝟙 X) (-𝟙 Y) = 𝟙 _ := by
  unfold action
  rw [precompose_id,Category.id_comp,← postcompose_comp,Preadditive.neg_comp,
    Category.id_comp,neg_neg,postcompose_id]

/-- Omitting the sign only on the degree −1 input leg gives the
negative of that leg. This statement is on cochains. -/
theorem bare (x : Cochain X Y (-1)) :
    -((bothShift X Y (-1)).f (-1) x) = x.shift (-1) := by
  change -(((-1:ℤ)*(-1)).negOnePow • x.shift (-1)) = _
  simp [Units.smul_def]

theorem distinct :
    ∃ z : H, homologyMap signMap (-1) z ≠ -homologyMap signMap (-1) z := by
  let z := coordinates.symm unitSlot
  refine ⟨z, fun he => opposite ?_⟩
  have t := congrArg (fun w => homologyMap signMap (-1) w) he
  dsimp only at t
  have sq : signMap ≫ signMap = 𝟙 _ := sign_twice pair target
  rw [map_neg,← ModuleCat.comp_apply,← homologyMap_comp,sq,homologyMap_id] at t
  change z = -z at t
  have w := congrArg coordinates t
  rwa [map_neg,show coordinates z = unitSlot from coordinates.apply_symm_apply _] at w

theorem earlier : target.IsStrictlyGE (-1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i h
  exact isZero_single_obj_X _ _ _ _ (by omega)

attribute [local instance] earlier

abbrev leftLeg := (finiteIso pair target cover (-1) 1 (-1) projectives).hom
abbrev rightLeg := (finiteIso pair target cover 0 1 (-1) projectives).hom

abbrev across :=
  homologyMap (move cover (𝟙 pair) (-𝟙 target)
    (show (-1:ℤ)-(-1)-1 ≤ 0-(-1)-1 by decide) (min (-1) (-1-(-1)-1))) (-1) ≫
  (origin cover pair target 0 1 (0-(-1)-1) (min (-1) (-1-(-1)-1)) (min 0 (0-(-1)-1))
    (-1) projectives (by decide) (by decide) (by decide) (by decide)).hom

/-- Use a genuine chain map whose degree −1 component omits the
translation sign. There is no assertion that dropping signs simultaneously
in all degrees defines a chain map. -/
abbrev wrong := -toWords cover pair target (-1) (-1) (-1) le_rfl

theorem wrong_entry (x : Cochain pair target (-1)) :
    letI := shiftLower target (-1) (-1) le_rfl
    (wrong.f (-1)) x =
      (forward ((tail pair (-1))⟦(-1:ℤ)⟧) (target⟦(-1:ℤ)⟧) cover).f (-1)
        (((Cochain.ofHom (ι pair (-1))).comp x (zero_add (-1))).shift (-1)) := by
  letI := shiftLower target (-1) (-1) le_rfl
  let y := (Cochain.ofHom (ι pair (-1))).comp x (zero_add (-1))
  let f := (forward ((tail pair (-1))⟦(-1:ℤ)⟧) (target⟦(-1:ℤ)⟧) cover).f (-1)
  change -f ((bothShift _ _ (-1)).f (-1) y) = f (y.shift (-1))
  rw [← map_neg]
  exact congrArg f (bare y)

theorem wrong_class : homologyMap wrong (-1) = -leftLeg := by
  unfold wrong
  rw [homologyMap_neg]
  rfl

theorem check_sign :
    leftLeg ≫ across = homologyMap signMap (-1) ≫ rightLeg ∧
    homologyMap wrong (-1) ≫ across ≠ homologyMap signMap (-1) ≫ rightLeg := by
  have e : leftLeg ≫ across = homologyMap signMap (-1) ≫ rightLeg :=
    finite_natural cover (𝟙 pair) (-𝟙 target) (-1) 0 1 1 (-1) (by decide) projectives projectives
  refine ⟨e,fun h => ?_⟩
  rw [wrong_class,Preadditive.neg_comp,e,← Preadditive.neg_comp] at h
  have t := (cancel_mono rightLeg).mp h
  obtain ⟨z,hz⟩ := distinct
  exact hz (ConcreteCategory.congr_hom t.symm z)

end GLCAmitsurRefine
