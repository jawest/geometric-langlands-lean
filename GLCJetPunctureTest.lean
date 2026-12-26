import GLCJetPunctureCover
import GLCJetPunctureGlue
import GLCJetMomentTest

/-! Restrict the original chart inverses and test them at a point in both opens. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
open IsLocalization

theorem backward_agree (k : Type u) [Field k] [CharZero k] (p : Localization.Away (t k)) :
    invOn k false (transition k (planeRes k p)) =
      coneRes k true (backward k true p) := by
  exact (DFunLike.congr_fun (inverses_agree k) (planeRes k p)).trans
    (DFunLike.congr_fun (backward_square k true) p)

local notation "S" => (MvPolynomial (Fin 3) ℚ ⧸ coneIdeal ℚ)
local notation "T" => Polynomial (Polynomial ℚ)
local notation "A" => Localization.Away (eC ℚ * fC ℚ)
local notation "B" => Localization.Away (x ℚ * t ℚ)
local notation "a₀" => algebraMap S A
local notation "b₀" => algebraMap T B

/-- The cone point (3,−12,−12) has ef = −36. -/
def pt : A →+* ℚ := Away.lift (eC ℚ * fC ℚ) (g := readAt false 2 3)
  (isUnit_iff_ne_zero.mpr (by rw [map_mul,x_test.1,x_test.2.1]; norm_num))

theorem pt_on (c : S) : pt (a₀ c) = readAt false 2 3 c := Away.lift_eq _ _ _

theorem sample (b : Bool) (u v : ℚ)
    (hb : readAt b u v = readAt false 2 3) (hu : u*v ≠ 0) (p : T) :
    pt (invOn ℚ b (b₀ p)) = subst ℚ (RingHom.id ℚ) u v p := by
  let g := subst ℚ (RingHom.id ℚ) u v
  have h : IsUnit (g (x ℚ * t ℚ)) := by
    rw [map_mul,show g (x ℚ) = u from subst_x _ _ _ _,show g (t ℚ) = v from subst_t _ _ _ _]
    exact isUnit_iff_ne_zero.mpr hu
  let q : B →+* ℚ := Away.lift _ (g := g) h
  have hq (w : T) : q (b₀ w) = g w := Away.lift_eq _ _ _
  have commute : q.comp (mapOn ℚ b) = pt := by
    apply loc_ext (eC ℚ * fC ℚ)
    apply RingHom.ext
    intro c
    rw [RingHom.comp_apply,RingHom.comp_apply,map_on,hq,RingHom.comp_apply,pt_on,← hb]
    exact (readAt_apply b u v c).symm
  rw [← commute,RingHom.comp_apply]
  have eq : mapOn ℚ b (invOn ℚ b (b₀ p)) = b₀ p := DFunLike.congr_fun (double_right ℚ b) _
  rw [eq,hq]

theorem nonzero_pair :
    pt (a₀ (eC ℚ * fC ℚ)) = -36 ∧
    pt (invOn ℚ false (b₀ (x ℚ))) = 2 ∧ pt (invOn ℚ false (b₀ (t ℚ))) = 3 ∧
    pt (invOn ℚ true (b₀ (x ℚ))) = 1/2 ∧ pt (invOn ℚ true (b₀ (t ℚ))) = -12 := by
  rw [pt_on,map_mul,x_test.1,x_test.2.1,
    sample false 2 3 rfl (by norm_num),sample false 2 3 rfl (by norm_num),
    sample true (1/2) (-12) y_test (by norm_num),sample true (1/2) (-12) y_test (by norm_num),
    subst_x,subst_x,subst_t,subst_t]
  norm_num

theorem orientation :
    pt (invOn ℚ false (transition ℚ (b₀ (t ℚ)))) = -12 ∧
    pt (invOn ℚ false (transition ℚ (b₀ (t ℚ)))) ≠ 12 ∧
    pt (invOn ℚ true (b₀ (x ℚ))) ≠ 2 := by
  have h : invOn ℚ false (transition ℚ (b₀ (t ℚ))) = invOn ℚ true (b₀ (t ℚ)) :=
    DFunLike.congr_fun (inverses_agree ℚ) _
  rw [h,nonzero_pair.2.2.2.2,nonzero_pair.2.2.2.1]
  norm_num

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
