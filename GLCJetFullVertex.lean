import GLCJetFullBase
namespace GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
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
local notation "A" => Localization.Away (eC k * fC k)
local notation "B" => Localization.Away (x k * t k)
local notation "V" => Localization.Away (t k)
local notation "sp" D:max => Spec (CommRingCat.of D)
local notation "L" => Localization.Away (x k)
local notation "P" => Polynomial k

def erase : T →+* P := Polynomial.evalRingHom 0

def aug : S →+* k := (Polynomial.evalRingHom 0).comp ((erase k).comp (north k).toRingHom)

omit [CharZero k] in
theorem erase_C (a : P) : erase k (Polynomial.C a) = a := Polynomial.eval_C

omit [CharZero k] in
theorem erase_t : erase k (t k) = 0 := Polynomial.eval_X

theorem aug_C (a : k) : aug k (algebraMap k S a) = a := by
  change Polynomial.eval 0 (erase k (north k (algebraMap k S a))) = a
  rw [AlgHom.commutes]
  change Polynomial.eval 0 (erase k (Polynomial.C (Polynomial.C a))) = a
  rw [erase_C,Polynomial.eval_C]

theorem aug_zero : aug k (eC k) = 0 ∧ aug k (fC k) = 0 ∧ aug k (hC k) = 0 := by
  simp only [aug,RingHom.comp_apply,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    north_e,north_f,north_h,map_mul,erase_t,mul_zero,map_zero,and_self]

theorem aug_kernel : RingHom.ker (aug k) = vertex k := by
  apply le_antisymm
  · let q := Ideal.Quotient.mk (vertex k)
    have h := (vertex_le k (vertex k)).mp le_rfl
    have e : q = (q.comp (algebraMap k S)).comp (aug k) := by
      apply cone_ext
      · intro a; rw [RingHom.comp_apply,aug_C]; rfl
      · rw [RingHom.comp_apply,(aug_zero k).1,map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h.1
      · rw [RingHom.comp_apply,(aug_zero k).2.1,map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h.2.1
      · rw [RingHom.comp_apply,(aug_zero k).2.2,map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr h.2.2
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q a = 0
    rw [e,RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]
  · rw [vertex_le]; exact aug_zero k

theorem erase_chart (b : Bool) : (erase k).comp (chart k b).toRingHom =
    (algebraMap k P).comp (aug k) := by
  apply cone_ext
  · intro a
    change erase k (chart k b (algebraMap k S a)) = algebraMap k P (aug k (algebraMap k S a))
    rw [aug_C,AlgHom.commutes]
    exact erase_C k _
  all_goals
    cases b <;> simp only [RingHom.comp_apply,chart,Bool.false_eq_true,if_false,if_true,
      AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,north_e,north_f,north_h,south_e,south_f,
      south_h,map_mul,erase_t,mul_zero,(aug_zero k).1,(aug_zero k).2.1,(aug_zero k).2.2,map_zero]

/-- Affine universal property, with no reduction of the scheme fiber. -/
theorem affine_zero (b : Bool) : IsPushout
    (CommRingCat.ofHom (chart k b).toRingHom) (CommRingCat.ofHom (aug k))
    (CommRingCat.ofHom (erase k)) (CommRingCat.ofHom (algebraMap k P)) := by
  have eq := congrArg CommRingCat.ofHom (erase_chart k b)
  rw [CommRingCat.ofHom_comp,CommRingCat.ofHom_comp] at eq
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk eq
    (fun s => CommRingCat.ofHom (s.inl.hom.comp Polynomial.C)) ?_ ?_ ?_)
  · intro s
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change s.inl.hom (Polynomial.C (erase k (Polynomial.C a))) = _
      rw [erase_C]
    · have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (pivot k b)
      change s.inl.hom (chart k b (pivot k b)) = s.inr.hom (aug k (pivot k b)) at h
      have z : aug k (pivot k b) = 0 := by
        cases b
        · exact (aug_zero k).1
        · exact (aug_zero k).2.1
      rw [primary,z,map_zero] at h
      change s.inl.hom (Polynomial.C (erase k (t k))) = s.inl.hom (t k)
      rw [erase_t,map_zero,map_zero,h]
  · intro s
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) (algebraMap k S a)
    change s.inl.hom (chart k b (algebraMap k S a)) = s.inr.hom (aug k (algebraMap k S a)) at h
    rw [AlgHom.commutes,aug_C] at h
    exact h
  · intro s m hm _
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) (Polynomial.C a)
    change m.hom (erase k (Polynomial.C a)) = s.inl.hom (Polynomial.C a) at h
    rw [erase_C] at h
    exact h

def vertexIn : sp k ⟶ sp S := Spec.map (CommRingCat.ofHom (aug k))
def zeroIn : sp P ⟶ sp T := Spec.map (CommRingCat.ofHom (erase k))
def basePoint (_ : Bool) : sp P ⟶ sp k := Spec.map (CommRingCat.ofHom (algebraMap k P))

theorem vertex_chart (b : Bool) : IsPullback (zeroIn k) (basePoint k b) (localMap k b)
    (vertexIn k) := isPullback_Spec_map_isPushout _ _ _ _ (affine_zero k b)

end
end GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
