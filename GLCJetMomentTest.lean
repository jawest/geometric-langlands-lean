import GLCJetMomentForm
import GLCJetMomentIso

/-! On the same nonzero cotangent vector the two coordinates agree.
Reversing the fiber sign already gives the wrong diagonal coordinate. -/
namespace GLCJet.LineSlTwo.Gr.Moment
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
local notation "S" => (MvPolynomial (Fin 3) ℚ ⧸ coneIdeal ℚ)

def readAt (b : Bool) (a d : ℚ) : S →+* ℚ :=
  (subst ℚ (RingHom.id ℚ) a d).comp (chart ℚ b).toRingHom

theorem readAt_apply (b : Bool) (a d : ℚ) (p : S) :
    readAt b a d p = subst ℚ (RingHom.id ℚ) a d (chart ℚ b p) := rfl

theorem x_test : readAt false 2 3 (eC ℚ) = 3 ∧
    readAt false 2 3 (fC ℚ) = -12 ∧ readAt false 2 3 (hC ℚ) = -12 := by
  simp only [readAt_apply,chart,
    Bool.false_eq_true,if_false,north_e,north_f,north_h,map_mul,map_neg,map_pow,
    map_ofNat,subst_x,subst_t]
  norm_num

theorem y_test : readAt true (1/2) (-12) = readAt false 2 3 := by
  apply cone_ext ℚ
  · intro c
    simp only [readAt_apply,AlgHom.commutes,subst_const]
  · rw [x_test.1]
    simp only [readAt_apply,chart,if_true,
      south_e,map_mul,map_neg,map_pow,subst_x,subst_t]
    norm_num
  · rw [x_test.2.1]
    simp only [readAt_apply,chart,if_true,
      south_f,subst_t]
  · rw [x_test.2.2]
    simp only [readAt_apply,chart,if_true,
      south_h,map_mul,map_ofNat,subst_x,subst_t]
    norm_num

theorem wrong_fiber_sign : readAt true (1/2) 12 (hC ℚ) = 12 ∧
    readAt true (1/2) 12 ≠ readAt false 2 3 := by
  have hx : readAt true (1/2) 12 (hC ℚ) = 12 := by
    simp only [readAt_apply,chart,if_true,
      south_h,map_mul,map_ofNat,subst_x,subst_t]
    norm_num
  refine ⟨hx, fun bad => ?_⟩
  rw [bad,x_test.2.2] at hx
  norm_num at hx

end
end GLCJet.LineSlTwo.Gr.Moment
