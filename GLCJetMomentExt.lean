import GLCJetMomentCharts
import Mathlib.RingTheory.Localization.Away.Basic

/-! Coordinate tests for maps from the cone, chart, and principal opens. -/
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
variable {A : Type*} [CommRing A]

omit [CharZero k] in
theorem cone_ext {p q : S →+* A}
    (hc : ∀ c : k, p (algebraMap k S c) = q (algebraMap k S c))
    (he : p (eC k) = q (eC k)) (hf : p (fC k) = q (fC k))
    (hh : p (hC k) = q (hC k)) : p = q := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · intro i
    fin_cases i
    · exact he
    · exact hf
    · exact hh

omit [CharZero k] in
theorem signed_ext (b : Bool) {p q : S →+* A}
    (hc : ∀ c : k, p (algebraMap k S c) = q (algebraMap k S c))
    (he : p (pivot k b) = q (pivot k b))
    (hf : p (pivot k (!b)) = q (pivot k (!b)))
    (hh : p (signed k b) = q (signed k b)) : p = q := by
  cases b
  · exact cone_ext k hc he hf hh
  · change p (-hC k) = q (-hC k) at hh
    rw [map_neg,map_neg,neg_inj] at hh
    exact cone_ext k hc hf he hh

omit [CharZero k] in
theorem plane_ext {p q : T →+* A}
    (hc : ∀ c : k, p (algebraMap k T c) = q (algebraMap k T c))
    (hx : p (x k) = q (x k)) (ht : p (t k) = q (t k)) : p = q := by
  apply Polynomial.ringHom_ext _ ht
  suffices p.comp Polynomial.C = q.comp Polynomial.C from DFunLike.congr_fun this
  exact Polynomial.ringHom_ext hc hx

def subst (f : k →+* A) (a b : A) : T →+* A :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f a) b

omit [CharZero k] in
theorem subst_const (f : k →+* A) (a b : A) (c : k) :
    subst k f a b (algebraMap k T c) = f c := by
  change Polynomial.eval₂ _ b (Polynomial.C (Polynomial.C c)) = _
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_C _ _

omit [CharZero k] in
theorem subst_x (f : k →+* A) (a b : A) : subst k f a b (x k) = a := by
  unfold subst x
  simp

omit [CharZero k] in
theorem subst_t (f : k →+* A) (a b : A) : subst k f a b (t k) = b := by
  unfold subst t
  simp

theorem loc_ext {B : Type*} [CommRing B] (a : B)
    {p q : Localization.Away a →+* A}
    (h : p.comp (algebraMap B _) = q.comp (algebraMap B _)) : p = q :=
  IsLocalization.ringHom_ext (Submonoid.powers a) h

end
end GLCJet.LineSlTwo.Gr.Moment
