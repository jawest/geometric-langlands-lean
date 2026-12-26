import GLCJetFlagIso

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200

def rational (b : Bool) (a d : ℚ) : Coord ℚ b →+* ℚ :=
  (subst ℚ (RingHom.id ℚ) a d).comp (toChart ℚ b)

theorem rational_cone (b : Bool) (a d : ℚ) :
    (rational b a d).comp (cone ℚ b) = readAt b a d := by
  apply RingHom.ext
  intro c
  rw [RingHom.comp_apply,rational,RingHom.comp_apply,to_cone,readAt_apply]

theorem rational_agree :
    (rational true (1/2) (-12)).comp (cone ℚ true) =
      (rational false 2 3).comp (cone ℚ false) := by
  rw [rational_cone,rational_cone,y_test]

theorem readings :
    rational false 2 3 (slope ℚ false) = 2 ∧
    rational true (1/2) (-12) (slope ℚ true) = 1/2 ∧
    rational false 2 3 (cone ℚ false (eC ℚ)) = 3 ∧
    rational true (1/2) (-12) (cone ℚ true (fC ℚ)) = -12 ∧
    rational true (1/2) (-12) (cone ℚ true (hC ℚ)) = -12 := by
  have h (b : Bool) (a d : ℚ) : rational b a d (slope ℚ b) = a := by
    rw [rational,RingHom.comp_apply,to_slope,subst_x]
  refine ⟨h _ _ _,h _ _ _,?_,?_,?_⟩
  · rw [← RingHom.comp_apply,rational_cone,x_test.1]
  · rw [← RingHom.comp_apply,rational_cone,y_test,x_test.2.1]
  · rw [← RingHom.comp_apply,rational_cone,y_test,x_test.2.2]

/-- Changing only the diagonal sign preserves the cone but loses the required line. -/
theorem sign_test :
    incident false (2:ℚ) (-6) 3 (-12) ∧
    incident true (1/2:ℚ) (-6) 3 (-12) ∧
    (12:ℚ)^2 + 4*(-12)*3 = 0 ∧ ¬ incident false (2:ℚ) 6 3 (-12) := by
  norm_num [criterion]

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
