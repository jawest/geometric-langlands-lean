import GLCJetMomentVertex

/-! The cotangent overlap as an involution of k[X,t][1/X]. -/
namespace GLCJet.LineSlTwo.Gr.Moment
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
open IsLocalization
local notation "L" => Localization.Away (x k)
local notation "j" => algebraMap T L

def y : L := Away.invSelf (x k)

theorem xy : j (x k) * y k = 1 := Away.mul_invSelf _

theorem y_unit : IsUnit (y k) :=
  isUnit_iff_exists_inv.mpr ⟨j (x k), (mul_comm _ _).trans (xy k)⟩

def change : T →+* L :=
  subst k ((j).comp (algebraMap k T)) (y k) (-(j (x k))^2 * j (t k))

theorem change_x : change k (x k) = y k := subst_x k _ _ _
theorem change_t : change k (t k) = -(j (x k))^2 * j (t k) := subst_t k _ _ _
theorem change_c (c : k) :
    change k (algebraMap k T c) = j (algebraMap k T c) := subst_const k _ _ _ _

def flip : L →+* L :=
  Away.lift (x k) (g := change k) (by rw [change_x]; exact y_unit k)

theorem flip_on (p : T) : flip k (j p) = change k p := Away.lift_eq _ _ _

theorem flip_y : flip k (y k) = j (x k) := by
  have h := congrArg (flip k) (xy k)
  rw [map_mul,flip_on,change_x,map_one] at h
  apply (y_unit k).mul_right_inj.mp
  rw [h,mul_comm,xy]

theorem flip_t : flip k (change k (t k)) = j (t k) := by
  rw [change_t,map_mul,map_neg,map_pow,flip_on,change_x,flip_on,change_t]
  calc
    _ = (j (x k) * y k)^2 * j (t k) := by ring
    _ = _ := by rw [xy,one_pow,one_mul]

theorem flip_twice : (flip k).comp (flip k) = RingHom.id L := by
  apply loc_ext (x k)
  apply plane_ext k
  · intro c
    simp only [RingHom.comp_apply,flip_on,change_c,RingHom.id_apply]
  · simp only [RingHom.comp_apply,flip_on,change_x,flip_y,RingHom.id_apply]
  · simp only [RingHom.comp_apply,flip_on,flip_t,RingHom.id_apply]

def overlap : L ≃+* L := RingEquiv.ofRingHom (flip k) (flip k) (flip_twice k) (flip_twice k)

theorem change_zero :
    Ideal.map (change k) (zeroSection k) = Ideal.map j (zeroSection k) := by
  rw [zeroSection,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton,change_t]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  · rw [Ideal.span_singleton_le_iff_mem]
    have h : j (t k) = -(y k)^2 * (-(j (x k))^2 * j (t k)) := by
      calc
        _ = (j (x k) * y k)^2 * j (t k) := by rw [xy,one_pow,one_mul]
        _ = _ := by ring
    have hh := Ideal.mul_mem_left (Ideal.span {-(j (x k))^2 * j (t k)}) (-(y k)^2)
      (Ideal.subset_span (Set.mem_singleton (-(j (x k))^2 * j (t k))))
    rw [← h] at hh
    exact hh

variable [CharZero k]

theorem glue : (change k).comp (south k).toRingHom = (j).comp (north k).toRingHom := by
  apply cone_ext k
  · intro c
    change change k (south k (algebraMap k S c)) = j (north k (algebraMap k S c))
    rw [AlgHom.commutes,AlgHom.commutes,change_c]
  · change change k (south k (eC k)) = j (north k (eC k))
    rw [north_e,south_e,map_mul,map_neg,map_pow,change_x,change_t]
    calc
      _ = (j (x k) * y k)^2 * j (t k) := by ring
      _ = _ := by rw [xy,one_pow,one_mul]
  · change change k (south k (fC k)) = j (north k (fC k))
    rw [north_f,south_f,change_t,map_mul,map_neg,map_pow]
  · change change k (south k (hC k)) = j (north k (hC k))
    rw [north_h,south_h,map_mul,map_mul,map_ofNat,change_x,change_t,
      map_mul,map_mul,map_neg,map_ofNat]
    calc
      _ = (j (x k) * y k) * (-2 * j (x k) * j (t k)) := by ring
      _ = _ := by rw [xy,one_mul]

end
end GLCJet.LineSlTwo.Gr.Moment
