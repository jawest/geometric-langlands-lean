import GLCJetMomentIso

/-! Restriction of the two chart equivalences to D(ef) and D(Xt). -/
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

omit [CharZero k] in
theorem cone_unit (c : Bool) : IsUnit (a₀ (pivot k c)) := by
  have h : IsUnit (a₀ (eC k * fC k)) := Away.algebraMap_isUnit _
  rw [map_mul,IsUnit.mul_iff] at h
  cases c
  · exact h.1
  · exact h.2

omit [CharZero k] in
theorem plane_units : IsUnit (b₀ (x k)) ∧ IsUnit (b₀ (t k)) := by
  rw [← IsUnit.mul_iff,← map_mul]
  exact Away.algebraMap_isUnit _

def coneRes : U →+* A := Away.lift (pivot k b) (g := a₀) (cone_unit k b)
def planeRes : V →+* B := Away.lift (t k) (g := b₀) (plane_units k).2

omit [CharZero k] in
theorem cone_on (c : S) : coneRes k b (i c) = a₀ c := Away.lift_eq _ _ _
omit [CharZero k] in
theorem plane_on (p : T) : planeRes k (j p) = b₀ p := Away.lift_eq _ _ _

def fromPlane : T →+* A := (coneRes k b).comp (recover k b)

omit [CharZero k] in
theorem from_t : fromPlane k b (t k) = a₀ (pivot k b) := by
  rw [fromPlane,RingHom.comp_apply,recover_t,cone_on]

omit [CharZero k] in
theorem from_x : fromPlane k b (x k) = coneRes k b (coord k b) := by
  rw [fromPlane,RingHom.comp_apply,recover_x]

theorem recover_after (c : S) : fromPlane k b (chart k b c) = a₀ c := by
  have h := DFunLike.congr_fun (left k b) (i c)
  rw [RingHom.comp_apply,forward_on,backward_on,RingHom.id_apply] at h
  rw [fromPlane,RingHom.comp_apply,h,cone_on]

theorem from_unit : IsUnit (fromPlane k b (x k * t k)) := by
  have h := cone_unit k (!b)
  rw [← recover_after k b (pivot k (!b))] at h
  rw [secondary,map_mul,map_neg,map_pow,IsUnit.mul_iff] at h
  rw [map_mul,IsUnit.mul_iff]
  have h' : IsUnit (fromPlane k b (x k) ^ 2) := by simpa using h.1.neg
  rw [sq,IsUnit.mul_iff] at h'
  exact ⟨h'.1,h.2⟩

theorem to_unit : IsUnit (b₀ (chart k b (eC k * fC k))) := by
  have hu : IsUnit (b₀ (chart k b (pivot k b))) := by
    rw [primary]; exact (plane_units k).2
  have hv : IsUnit (b₀ (chart k b (pivot k (!b)))) := by
    rw [secondary,map_mul,map_neg,map_pow]
    exact ((plane_units k).1.pow 2).neg.mul (plane_units k).2
  rw [map_mul,map_mul,IsUnit.mul_iff]
  cases b
  · exact ⟨hu,hv⟩
  · exact ⟨hv,hu⟩

def invOn : B →+* A := Away.lift _ (g := fromPlane k b) (from_unit k b)
def mapOn : A →+* B := Away.lift _ (g := (b₀).comp (chart k b).toRingHom) (to_unit k b)

theorem inv_on (p : T) : invOn k b (b₀ p) = fromPlane k b p := Away.lift_eq _ _ _
theorem map_on (c : S) : mapOn k b (a₀ c) = b₀ (chart k b c) := Away.lift_eq _ _ _

theorem backward_square :
    (invOn k b).comp (planeRes k) = (coneRes k b).comp (backward k b) := by
  apply loc_ext (t k)
  apply RingHom.ext
  intro p
  simp only [RingHom.comp_apply,plane_on,inv_on,backward_on,fromPlane]

theorem forward_square :
    (mapOn k b).comp (coneRes k b) = (planeRes k).comp (forward k b) := by
  apply loc_ext (pivot k b)
  apply RingHom.ext
  intro c
  simp only [RingHom.comp_apply,cone_on,map_on,forward_on,plane_on]

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture
