import GLCJetMomentCoord

/-! On each pivot open the moment map has an explicit two-sided inverse. -/
namespace GLCJet.LineSlTwo.Gr.Moment
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
open IsLocalization
variable (b : Bool)
local notation "U" => Localization.Away (pivot k b)
local notation "V" => Localization.Away (t k)
local notation "i" => algebraMap S U
local notation "j" => algebraMap T V

def forward : U →+* V :=
  Away.lift (pivot k b) (g := (j).comp (chart k b).toRingHom) (by
    change IsUnit (j (chart k b (pivot k b)))
    rw [primary]
    exact Away.algebraMap_isUnit _)

theorem forward_on (a : S) : forward k b (i a) = j (chart k b a) :=
  Away.lift_eq _ _ _

def recover : T →+* U := subst k ((i).comp (algebraMap k S)) (coord k b) (i (pivot k b))

omit [CharZero k] in
theorem recover_t : recover k b (t k) = i (pivot k b) := subst_t k _ _ _
omit [CharZero k] in
theorem recover_x : recover k b (x k) = coord k b := subst_x k _ _ _
omit [CharZero k] in
theorem recover_c (c : k) : recover k b (algebraMap k T c) = i (algebraMap k S c) :=
  subst_const k _ _ _ _

def backward : V →+* U :=
  Away.lift (t k) (g := recover k b) (by
    rw [recover_t]; exact Away.algebraMap_isUnit _)

omit [CharZero k] in
theorem backward_on (a : T) : backward k b (j a) = recover k b a :=
  Away.lift_eq _ _ _

theorem left : (backward k b).comp (forward k b) = RingHom.id U := by
  apply loc_ext (pivot k b)
  apply signed_ext k b
  · intro c
    simp only [RingHom.comp_apply,forward_on,backward_on,RingHom.id_apply,
      AlgHom.commutes,recover_c]
  · simp only [RingHom.comp_apply,forward_on,backward_on,RingHom.id_apply,primary,recover_t]
  · simp only [RingHom.comp_apply,forward_on,backward_on,RingHom.id_apply,
      secondary,map_mul,map_neg,map_pow,recover_x,recover_t]
    exact coord_other k b
  · simp only [RingHom.comp_apply,forward_on,backward_on,RingHom.id_apply,
      diagonal,map_mul,map_neg,map_ofNat,recover_x,recover_t]
    exact coord_eq k b

theorem forward_coord : forward k b (coord k b) = j (x k) := by
  have h := congrArg (forward k b) (coord_eq k b)
  unfold loc at h
  rw [map_mul,map_mul,map_neg,map_ofNat,forward_on,forward_on,primary,diagonal,
    map_mul,map_mul,map_neg,map_ofNat] at h
  have h₂ : IsUnit (2:V) := by
    have hh := (isUnit_iff_ne_zero.mpr (by norm_num : (2:k) ≠ 0)).map
      ((j).comp (algebraMap k T))
    rw [map_ofNat] at hh
    exact hh
  exact (h₂.neg.mul_right_inj.mp ((show IsUnit (j (t k)) from Away.algebraMap_isUnit (t k)).mul_left_inj.mp h))

theorem right : (forward k b).comp (backward k b) = RingHom.id V := by
  apply loc_ext (t k)
  apply plane_ext k
  · intro c
    simp only [RingHom.comp_apply,backward_on,recover_c,forward_on,RingHom.id_apply,
      AlgHom.commutes]
  · simp only [RingHom.comp_apply,backward_on,recover_x,forward_coord,RingHom.id_apply]
  · simp only [RingHom.comp_apply,backward_on,recover_t,forward_on,primary,RingHom.id_apply]

def openEquiv : U ≃+* V :=
  RingEquiv.ofRingHom (forward k b) (backward k b) (right k b) (left k b)

theorem openEquiv_on (a : S) : openEquiv k b (i a) = j (chart k b a) :=
  forward_on k b a

end
end GLCJet.LineSlTwo.Gr.Moment
