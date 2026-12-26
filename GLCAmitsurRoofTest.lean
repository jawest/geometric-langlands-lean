import GLCAmitsurRoofWord
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Tactic.NormNum

/-! A finite free faithfully flat cover without an algebra retraction.
Constant coefficient of the reduced representative is a unital linear functional. -/
open Polynomial
namespace GLCAmitsurRoofTest
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000

def poly : ℤ[X] := X ^ 2 + C 1
abbrev B := AdjoinRoot poly
def J : B := AdjoinRoot.root poly

theorem monic : poly.Monic := monic_X_pow_add_C _ (by decide)
theorem degree_two : degree poly = 2 := by
  rw [poly, degree_X_pow_add_C (by decide : 0 < 2)]
  rfl

theorem square : J ^ 2 + 1 = 0 := by
  have h : aeval J poly = 0 := (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self
  simpa [poly] using h

theorem no_section : IsEmpty (B →ₐ[ℤ] ℤ) := by
  refine ⟨fun f => ?_⟩
  have h := congrArg f square
  rw [map_add, map_pow, map_one, map_zero] at h
  exact (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg (f J)) zero_lt_one)) h

theorem cover_nontrivial : Nontrivial B :=
  AdjoinRoot.nontrivial poly (by rw [degree_two]; decide)

theorem cover_flat : Module.FaithfullyFlat ℤ B := by
  letI := cover_nontrivial
  letI := monic.free_adjoinRoot
  infer_instance

def coeff : B →ₗ[ℤ] ℤ := (lcoeff ℤ 0).comp (AdjoinRoot.modByMonicHom monic)

theorem coeff_one : coeff 1 = 1 := by
  change (AdjoinRoot.modByMonicHom monic 1).coeff 0 = 1
  rw [← map_one (AdjoinRoot.mk poly), AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff monic).mpr (by rw [degree_one,degree_two]; decide), coeff_one_zero]

theorem coeff_J : coeff J = 0 := by
  change (AdjoinRoot.modByMonicHom monic (AdjoinRoot.mk poly X)).coeff 0 = 0
  rw [AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff monic).mpr (by rw [degree_X,degree_two]; decide), coeff_X_zero]

theorem not_multiplicative : coeff (J * J) ≠ coeff J * coeff J := by
  rw [← pow_two, eq_neg_of_add_eq_zero_left square, map_neg, coeff_one, coeff_J]
  norm_num


open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory GLCAmitsurRoof
attribute [local instance] HasDerivedCategory.standard

abbrev line := ModuleCat.of ℤ ℤ
def twice : line ⟶ line := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

theorem line_projective : Projective line := IsProjective.iff_projective.mp inferInstance

theorem twice_mono : Mono twice := by
  apply (ModuleCat.mono_iff_injective _).mpr
  intro x y h
  change (2:ℤ) * x = (2:ℤ) * y at h
  exact mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0) h

attribute [local instance] line_projective twice_mono

abbrev target : ZCh ℤ := (single _ (ComplexShape.up ℤ) 0).obj line
abbrev source := quotientObject twice

theorem below : IsZero (target.X (-1)) :=
  isZero_single_obj_X _ _ _ _ (by decide)

abbrev comparison : HWord twice target B ≃ (Q.obj source ⟶ Q.obj target) :=
  resolved twice coeff coeff_one target below

/-- A map from the free resolution to the line, identity in degree zero. -/
def numerator : P twice ⟶ target :=
  mkHomToSingle (K := P twice) (j := 0) (e₀ twice).hom (by
    intro i h
    change i+1 = 0 at h
    rw [double_d_eq_zero₀ _ _ _ _ (by omega), Limits.zero_comp])

/-- A nullhomotopy would divide the identity by two over the integers. -/
theorem numerator_live : ¬ Nonempty (Homotopy numerator 0) := by
  rintro ⟨h⟩
  have e := h.comm 0
  unfold numerator at e
  rw [dNext_eq _ r01, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
    below.eq_of_tgt (h.hom 0 (-1)) 0, Limits.zero_comp, add_zero, HomologicalComplex.zero_f_apply,
    add_zero, mkHomToSingle_f, read_d] at e
  let t := singleObjXSelf (ComplexShape.up ℤ) 0 line
  let r : line ⟶ line := (e₁ twice).inv ≫ h.hom 1 0 ≫ t.hom
  have z : 𝟙 line = twice ≫ r := by
    have q := congrArg (fun v => (e₀ twice).inv ≫ v ≫ t.hom) e
    simpa only [r, t, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id] using q
  have b := congrArg (fun v => v (1 : ℤ)) z
  change (1 : ℤ) = r ((2:ℤ) * 1) at b
  rw [← smul_eq_mul, map_smul] at b
  change (1 : ℤ) = 2 * (r (1 : ℤ) : ℤ) at b
  omega

def roof : Q.obj source ⟶ Q.obj target := (denominatorIso twice).inv ≫ Q.map numerator

theorem roof_ne_zero : roof ≠ 0 := by
  intro h
  have e : Q.map numerator = Q.map 0 := by
    rw [Q.map_zero, ← cancel_epi (denominatorIso twice).inv, Limits.comp_zero]
    exact h
  exact numerator_live ((detected twice _ _).mp e)

theorem double_roof : roof + roof = 0 := by
  let v := (singleObjXSelf (ComplexShape.up ℤ) 0 line).inv
  have t : twice = 𝟙 line + 𝟙 line := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact two_mul (x : ℤ)
  have h : Homotopy (numerator + numerator) 0 := by
    apply track twice _ _ v
    · rw [HomologicalComplex.add_f_apply, HomologicalComplex.zero_f_apply, sub_zero]
      unfold numerator
      rw [mkHomToSingle_f]
      conv_rhs => arg 2; arg 1; rw [t]
      rw [Preadditive.add_comp, Category.id_comp, Preadditive.comp_add]
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 line 1 (by decide)).eq_of_tgt _ _
  have e := (detected twice _ _).mpr ⟨h⟩
  rw [Q.map_add, Q.map_zero] at e
  unfold roof
  rw [← Preadditive.comp_add, e, Limits.comp_zero]

theorem no_strict (f : source ⟶ target) : f = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  by_cases h : i = 0
  · subst i
    exact (source.isZero_of_isStrictlyGE 1 0 (by decide)).eq_of_src _ _
  · exact (isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _

theorem no_representative (f : source ⟶ target) : Q.map f ≠ roof := by
  rw [no_strict f, Q.map_zero]
  exact Ne.symm roof_ne_zero

def witness : HWord twice target B := wordClass twice coeff coeff_one target numerator

theorem hits : comparison witness = roof :=
  resolved_apply twice coeff coeff_one target below numerator

theorem nonzero : witness ≠ 0 := by
  intro h
  have e := hits
  rw [h, comparison, resolved_zero] at e
  exact roof_ne_zero e.symm

/-- The same word product applied directly to the unresolved source
misses the class. No horizontal coherence can repair this input. -/
theorem unresolved_zero
    (z : (GLCAmitsurWord.productHom B (portion source) (portion target)).homology 0) :
    z = 0 := by
  let e := GLCAmitsurWord.cohomologyIso (portion source) (portion target) coeff coeff_one 0
  obtain ⟨f,hf⟩ := strict_surjective (X := portion source) (Y := portion target) (e.inv z)
  have fz : f = 0 := by
    apply HomologicalComplex.hom_ext
    intro n
    by_cases h : n = 0
    · subst n
      exact (source.isZero_of_isStrictlyGE 1 0 (by decide)).eq_of_src _ _
    · exact (isZero_single_obj_X (ComplexShape.up ℤ) 0 line (n : ℤ) (by omega)).eq_of_tgt _ _
  have r : diagonalCycle f = 0 := by
    rw [fz]
    apply Subtype.ext
    apply Subtype.ext
    change GLCAmitsurBarCycles.diagonal (0 : portion source ⟶ portion target) = 0
    funext i j
    by_cases h : i = j
    · subst j; rw [GLCAmitsurBarCycles.diagonal_apply]; rfl
    · exact dif_neg h
  apply (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  rw [← hf, strictClass, r, map_zero, map_zero, map_zero]

end
end GLCAmitsurRoofTest
