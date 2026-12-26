import GLCBoundedKoszul

/-! The nonzero degree-two obstruction uses the bottom of the three-term
resolution. Its ordinary derived roof has no strict representative on the
good truncation. The cover is the diagonal into two copies. -/
open CategoryTheory CategoryTheory.Limits DerivedCategory
open HomologicalComplex hiding X
open GLCBoundedKoszul GLCAmitsurRoof GLCAmitsurBounded Polynomial

namespace GLCAmitsurBoundedTest
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] HasDerivedCategory.standard below above quasi

abbrev T : ZCh R := (single _ (ComplexShape.up ℤ) 0).obj line

theorem target_below : IsZero (T.X (-1)) :=
  isZero_single_obj_X _ _ _ _ (by decide)

def numerator : K ⟶ T := mkHomToSingle (K := K) (j := 0) (𝟙 line) (by
  intro i h
  change i+1 = 0 at h
  rw [(K.isZero_of_isStrictlyGE 0 i (by omega)).eq_of_src (K.d i 0) 0, Limits.zero_comp])

theorem live : ¬ Nonempty (Homotopy numerator 0) := by
  rintro ⟨h⟩
  have e := h.comm 0
  unfold numerator at e
  rw [dNext_eq _ r01, prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide),
    target_below.eq_of_tgt (h.hom 0 (-1)) 0, Limits.zero_comp, add_zero,
    HomologicalComplex.zero_f_apply, add_zero, mkHomToSingle_f, d0] at e
  let t := singleObjXSelf (ComplexShape.up ℤ) 0 line
  let r : plane ⟶ line := h.hom 1 0 ≫ t.hom
  have z : 𝟙 line = column ≫ r := by
    have q := congrArg (fun v => v ≫ t.hom) e
    simpa only [r,t,Category.assoc,Iso.inv_hom_id,Category.comp_id] using q
  have b := congrArg (fun v => v (1 : R)) z
  change (1:R) = r.hom ((X:R)*1,(-2:R)*1) at b
  have m : ((X:R)*1,(-2:R)*1) = (X:R) • ((1,0):R×R) + (-2:R) • ((0,1):R×R) := by
    apply Prod.ext <;> simp
  rw [m,map_add,map_smul,map_smul] at b
  change (1:R) = X * r.hom (1,0) + (-2:R) * r.hom (0,1) at b
  have w := congrArg (eval (0:ℤ)) b
  simp at w
  omega

theorem detected : Q.map numerator ≠ 0 := by
  intro h
  rw [← Q.map_zero (X := K) (Y := T)] at h
  exact live ((GLCBoundedProjective.detected 2 proj numerator 0).mp h)

def fraction : Q.obj S ⟶ Q.obj T := inv (Q.map s) ≫ Q.map numerator

theorem survives : fraction ≠ 0 := by
  intro h
  unfold fraction at h
  rw [← cancel_epi (Q.map s), IsIso.hom_inv_id_assoc, Limits.comp_zero] at h
  exact detected h

theorem no_representative (g : S ⟶ T) : Q.map g ≠ fraction := by
  have z : g = 0 := by
    apply HomologicalComplex.hom_ext
    intro i
    by_cases h : i = 0
    · subst i
      exact (S.isZero_of_isStrictlyGE 2 0 (by decide)).eq_of_src _ _
    · exact (isZero_single_obj_X _ _ _ _ h).eq_of_tgt _ _
  rw [z,Q.map_zero]
  exact Ne.symm survives

abbrev B := R × R
def ε : B →ₗ[R] R := LinearMap.fst R R R
theorem unital : ε 1 = 1 := rfl

def witness : WordH K T B := word ε unital numerator

theorem hits : roof ε unital 2 proj target_below s witness = fraction :=
  roof_apply ε unital 2 proj target_below s numerator

theorem nonzero : witness ≠ 0 := by
  intro h
  have u := hits
  rw [h,map_zero] at u
  exact survives u.symm

abbrev undo := shiftShiftNeg T (1:ℤ)

theorem first_shift :
    GLCBoundedProjective.shifted K (T⟦(1:ℤ)⟧) 2 proj (-1)
      ((HomotopyCategory.quotient _ _).map (numerator ≫ undo.inv)) ≠ 0 := by
  rw [GLCBoundedProjective.shifted_apply, Q.map_comp, Category.assoc]
  intro h
  apply detected
  rw [← cancel_mono (Q.map undo.inv ≫ ((Q.commShiftIso (-1:ℤ)).app (T⟦(1:ℤ)⟧)).hom),
    Limits.zero_comp]
  exact h

end
end GLCAmitsurBoundedTest
