import GLCJetFlagIdeal

namespace GLCJet.LineSlTwo.Gr.Moment.Incidence
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxRecDepth 2200
variable (k : Type u) [Field k] [CharZero k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "S" => (R ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "L" => Localization.Away (x k)
variable (b : Bool)

omit [CharZero k] in
theorem coord_ext {A : Type*} [CommRing A] {p q : Coord k b →+* A}
    (hc : ∀ a, p (cone k b a) = q (cone k b a))
    (hu : p (slope k b) = q (slope k b)) : p = q := by
  apply Ideal.Quotient.ringHom_ext
  exact Polynomial.ringHom_ext hc hu

def fromChart : T →+* Coord k b :=
  subst k ((cone k b).comp (algebraMap k S)) (slope k b) (cone k b (pivot k b))

omit [CharZero k] in
theorem from_x : fromChart k b (x k) = slope k b := subst_x k _ _ _

omit [CharZero k] in
theorem from_t : fromChart k b (t k) = cone k b (pivot k b) := subst_t k _ _ _

omit [CharZero k] in
theorem from_c (a : k) :
    fromChart k b (algebraMap k T a) = cone k b (algebraMap k S a) := subst_const k _ _ _ a

theorem from_cone :
    (fromChart k b).comp (chart k b).toRingHom = cone k b := by
  apply signed_ext k b
  · intro a
    change fromChart k b (chart k b (algebraMap k S a)) = _
    rw [AlgHom.commutes,from_c]
  · change fromChart k b (chart k b (pivot k b)) = _
    rw [primary,from_t]
  · change fromChart k b (chart k b (pivot k (!b))) = _
    rw [secondary,map_mul,map_neg,map_pow,from_x,from_t,(solve k b).2]
  · change fromChart k b (chart k b (signed k b)) = _
    rw [diagonal,map_mul,map_mul,map_neg,map_ofNat,from_x,from_t,← twice_diag,map_mul,
      map_ofNat,(solve k b).1]
    ring

theorem from_to : (fromChart k b).comp (toChart k b) = RingHom.id _ := by
  apply coord_ext
  · intro a
    rw [RingHom.comp_apply,to_cone]
    exact DFunLike.congr_fun (from_cone k b) a
  · rw [RingHom.comp_apply,to_slope,from_x,RingHom.id_apply]

theorem to_from : (toChart k b).comp (fromChart k b) = RingHom.id _ := by
  apply plane_ext
  · intro a
    rw [RingHom.comp_apply,from_c,to_cone,AlgHom.commutes,RingHom.id_apply]
  · rw [RingHom.comp_apply,from_x,to_slope,RingHom.id_apply]
  · rw [RingHom.comp_apply,from_t,to_cone,primary,RingHom.id_apply]

/-- No inversion of e or f. This includes the zero fiber. -/
def paramIso : Coord k b ≃+* T :=
  RingEquiv.ofRingHom (toChart k b) (fromChart k b) (to_from k b) (from_to k b)

theorem param_pivot : paramIso k b (cone k b (pivot k b)) = t k :=
  (to_cone k b _).trans (primary k b)

end
end GLCJet.LineSlTwo.Gr.Moment.Incidence
