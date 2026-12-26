import GLCJetPunctureMaps
import GLCJetMomentOverlap

/-! Inverse compatibility on the whole double localization, including fractions. -/
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "a₀" => algebraMap S A
local notation "b₀" => algebraMap T B
open IsLocalization
variable (b : Bool)
local notation "U" => Localization.Away (pivot k b)
local notation "V" => Localization.Away (t k)
local notation "i" => algebraMap S U
local notation "j" => algebraMap T V
local notation "L" => Localization.Away (x k)
local notation "j₀" => algebraMap T L

theorem double_left : (invOn k b).comp (mapOn k b) = RingHom.id A := by
  apply loc_ext (eC k * fC k)
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply,map_on,inv_on,recover_after,RingHom.id_apply]

theorem double_right : (mapOn k b).comp (invOn k b) = RingHom.id B := by
  apply loc_ext (x k * t k)
  apply RingHom.ext
  intro p
  have hr := DFunLike.congr_fun (right k b) (j p)
  rw [RingHom.comp_apply,backward_on,RingHom.id_apply] at hr
  have hs := DFunLike.congr_fun (forward_square k b) (recover k b p)
  rw [RingHom.comp_apply,RingHom.comp_apply,hr,plane_on] at hs
  rw [RingHom.comp_apply,RingHom.comp_apply,inv_on,RingHom.comp_apply,RingHom.id_apply]
  exact hs

def doubleEquiv : A ≃+* B :=
  RingEquiv.ofRingHom (mapOn k b) (invOn k b) (double_right k b) (double_left k b)

/-- The restriction of the old overlap to the locus with nonzero cotangent fiber. -/
def inc : L →+* B := Away.lift _ (g := b₀) (plane_units k).1

omit [CharZero k] in
theorem inc_on (p : T) : inc k (j₀ p) = b₀ p := Away.lift_eq _ _ _

omit [CharZero k] in
theorem transition_unit : IsUnit (inc k (change k (x k * t k))) := by
  rw [map_mul,change_x,change_t,map_mul,map_mul,map_neg,map_pow,inc_on,inc_on]
  exact ((y_unit k).map (inc k)).mul (((plane_units k).1.pow 2).neg.mul (plane_units k).2)

def transition : B →+* B :=
  Away.lift _ (g := (inc k).comp (change k)) (transition_unit k)

omit [CharZero k] in
theorem transition_on (p : T) : transition k (b₀ p) = inc k (change k p) := Away.lift_eq _ _ _

omit [CharZero k] in
theorem transition_flip : (transition k).comp (inc k) = (inc k).comp (flip k) := by
  apply loc_ext (x k)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,flip_on,inc_on,transition_on]

omit [CharZero k] in
theorem involutive : (transition k).comp (transition k) = RingHom.id B := by
  apply loc_ext (x k * t k)
  apply RingHom.ext
  intro p
  have h := DFunLike.congr_fun (transition_flip k) (change k p)
  have he := DFunLike.congr_fun (flip_twice k) (j₀ p)
  rw [RingHom.comp_apply,flip_on,RingHom.id_apply] at he
  rw [RingHom.comp_apply,RingHom.comp_apply,he,inc_on] at h
  rw [RingHom.comp_apply,RingHom.comp_apply,transition_on,RingHom.comp_apply,RingHom.id_apply]
  exact h

theorem maps_agree : (transition k).comp (mapOn k true) = mapOn k false := by
  apply loc_ext (eC k * fC k)
  apply RingHom.ext
  intro c
  have h : change k (south k c) = j₀ (north k c) := DFunLike.congr_fun (glue k) c
  simp only [RingHom.comp_apply,map_on,transition_on]
  change inc k (change k (south k c)) = b₀ (north k c)
  rw [h,inc_on]

/-- Pull back any fraction on the Y,s overlap, either directly in the
infinity frame, or after Y = 1/X and s = −X²t in the zero frame. -/
theorem inverses_agree : (invOn k false).comp (transition k) = invOn k true := by
  apply RingHom.ext
  intro p
  obtain ⟨c,rfl⟩ := (doubleEquiv k true).surjective p
  change invOn k false (transition k (mapOn k true c)) = invOn k true (mapOn k true c)
  have h : transition k (mapOn k true c) = mapOn k false c := DFunLike.congr_fun (maps_agree k) c
  rw [h]
  exact (DFunLike.congr_fun (double_left k false) c).trans
    (DFunLike.congr_fun (double_left k true) c).symm

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
