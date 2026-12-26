import GLCJetUpperRing

/-! The nilradical and its exact annihilator on the nonreduced chart. -/
namespace GLCJet.Upper
open DualNumber GLCJet.Incidence GLCJet.LineSlTwo.Gr
open GLCJet.LineSlTwo.Gr.Moment hiding diagonal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open GLCJet.LineSlTwo.Gr.Moment.Puncture.Full
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400
variable (k : Type u) [Field k]
local notation "D" => k[ε]
local notation "P" => Polynomial k
local notation "S" => (MvPolynomial (Fin 3) k ⧸ coneIdeal k)
local notation "T" => Polynomial (Polynomial k)
local notation "sp" A:max => Spec (CommRingCat.of A)
local notation "Q" => patchRing k
-- Use the same ring and semiring projections for polynomials over the dual numbers.
attribute [local instance 2000] CommRing.toRing Ring.toSemiring

def atZero : Q →+* D := descend k (RingHom.id _) 0 (mul_zero _)
def origin : Q →+* k := (Incidence.reduce k).comp (atZero k)
def red : Q →+* P := descend k (Infiber.scalar k) Polynomial.X
  (by rw [Infiber.scalar,RingHom.comp_apply,show Incidence.reduce k ε = 0 from rfl,
    map_zero,zero_mul])

theorem atZero_coeff (a : D) : atZero k (coeff k a) = a := descend_coeff k _ _ _ _
theorem atZero_X : atZero k (axisX k) = 0 := descend_X k _ _ _
theorem red_coeff (a : D) : red k (coeff k a) = Polynomial.C (Incidence.reduce k a) :=
  descend_coeff k (Infiber.scalar k) _ _ _
theorem red_X : red k (axisX k) = Polynomial.X := descend_X k _ _ _

theorem eta_ne : eta k ≠ 0 := by
  intro h
  exact eps_ne (k := k) ((atZero_coeff k ε).symm.trans
    ((congrArg (atZero k) h).trans (map_zero _)))

theorem eta_sq : eta k ^ 2 = 0 := by
  rw [eta,sq,← map_mul,eps_mul_eps,map_zero]

theorem red_eta : red k (eta k) = 0 := by
  rw [eta,red_coeff,show Incidence.reduce k ε = 0 from rfl,map_zero]

theorem red_kernel : RingHom.ker (red k) = Ideal.span {eta k} := by
  apply le_antisymm
  · let i := Ideal.Quotient.mk (Ideal.span {eta k})
    let j := i.comp (coeff k)
    let s := Polynomial.eval₂RingHom (j.comp (algebraMap k D)) (i (axisX k))
    have hj : j ε = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have e : i = s.comp (red k) := by
      apply patch_ext
      · intro a
        rw [RingHom.comp_apply,red_coeff]
        change j a = Polynomial.eval₂ _ _ (Polynomial.C _)
        rw [Polynomial.eval₂_C]
        exact (Infiber.factors k j hj a).symm
      · rw [RingHom.comp_apply,red_X]
        exact (Polynomial.eval₂_X _ _).symm
    intro r h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change i r = 0
    rw [e,RingHom.comp_apply,RingHom.mem_ker.mp h,map_zero]
  · rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,red_eta]

theorem nilpotent_iff (r : Q) : IsNilpotent r ↔ r ∈ Ideal.span {eta k} := by
  constructor
  · rintro ⟨n,h⟩
    rw [← red_kernel,RingHom.mem_ker]
    exact isNilpotent_iff_eq_zero.mp ⟨n,by rw [← map_pow,h,map_zero]⟩
  · rw [Ideal.mem_span_singleton]
    rintro ⟨s,rfl⟩
    exact ⟨2,by rw [mul_pow,eta_sq,zero_mul]⟩

theorem action (r : Q) : r * eta k = coeff k (atZero k r) * eta k := by
  obtain ⟨p,rfl⟩ := (show Function.Surjective (q k) from Ideal.Quotient.mk_surjective) r
  have h : (Polynomial.X : Polynomial D) ∣ p - Polynomial.C (p.eval 0) := by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_sub,
      Polynomial.eval_C,sub_self]
  obtain ⟨v,hv⟩ := h
  have e : q k p = axisX k * q k v + coeff k (p.eval 0) := by
    conv_lhs => rw [sub_eq_iff_eq_add.mp hv,map_add,map_mul]
    rfl
  rw [e,add_mul,mul_right_comm,show axisX k * eta k = 0 from
    (mul_comm _ _).trans (mixed k),zero_mul,zero_add,map_add,map_mul,atZero_X,
    zero_mul,zero_add,atZero_coeff]

theorem kills_iff (r : Q) : r * eta k = 0 ↔ origin k r = 0 := by
  constructor
  · intro h
    have e := congrArg (atZero k) h
    rw [map_mul,eta,atZero_coeff,map_zero] at e
    have s := congrArg TrivSqZeroExt.snd e
    rw [DualNumber.snd_mul] at s
    change TrivSqZeroExt.fst (atZero k r) = 0
    simpa using s
  · intro h
    have e : atZero k r ∈ RingHom.ker (Incidence.reduce k) := h
    rw [Infiber.reduce_kernel,Ideal.mem_span_singleton] at e
    obtain ⟨a,ha⟩ := e
    rw [action,ha,map_mul,mul_right_comm,← eta,← sq,eta_sq,zero_mul]

theorem annihilator :
    (Ideal.span {eta k}).annihilator = RingHom.ker (origin k) := by
  ext r
  exact (Submodule.mem_annihilator_span_singleton (R := Q) (eta k) r).trans (kills_iff k r)

theorem point_maximal : (RingHom.ker (origin k)).IsMaximal := by
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  exact ⟨coeff k (algebraMap k D c), by
    rw [origin,RingHom.comp_apply,atZero_coeff,Infiber.reduce_scalar]⟩

theorem red_surj : Function.Surjective (red k) := by
  let j := Polynomial.eval₂RingHom ((coeff k).comp (algebraMap k D)) (axisX k)
  have h : (red k).comp j = RingHom.id P := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,j,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
        red_coeff,Infiber.reduce_scalar,RingHom.id_apply]
    · simp only [RingHom.comp_apply,j,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
        red_X,RingHom.id_apply]
  exact fun p => ⟨j p,DFunLike.congr_fun h p⟩

theorem origin_X : origin k (axisX k) = 0 := by
  rw [origin,RingHom.comp_apply,atZero_X,map_zero]

/-- The only prime containing the annihilator is the closed point at X = 0. -/
theorem support_iff (p : Ideal Q) (hp : p.IsPrime) :
    (Ideal.span {eta k}).annihilator ≤ p ↔ p = RingHom.ker (origin k) := by
  rw [annihilator]
  exact ⟨fun h => ((point_maximal k).eq_of_le hp.ne_top h).symm, fun h => le_of_eq h.symm⟩

theorem not_at_one (p : Q →+* D) (h : p (eta k) = ε) : p (axisX k) ≠ 1 := by
  intro e
  have v := congrArg p (mixed k)
  rw [map_mul,h,e,mul_one,map_zero] at v
  exact eps_ne v

theorem sign [CharZero k] : eta k ≠ -eta k := by
  intro e
  have a := congrArg (atZero k) e
  rw [map_neg,eta,atZero_coeff] at a
  have b := congrArg TrivSqZeroExt.snd (eq_neg_iff_add_eq_zero.mp a)
  simp at b

end
end GLCJet.Upper
