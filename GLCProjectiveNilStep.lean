import GLCProjectiveNilOrder

/-! One correction. The only error in multiplying the positive and negative lifts is their product. The constant is provisionally assigned to the infinity chart. -/

namespace GLC1.ProjectiveLine.NilGauge
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000

open Polynomial Weight
open LaurentPolynomial (T invert)
variable {R : Type u} [CommRing R]
local notation "L" => LaurentPolynomial R

variable {I : Ideal R}

def Near (J : Ideal R) (u : R[X]ˣ) : Prop :=
  Small J (u.val.toLaurent - 1)

def product (u v : R[X]ˣ) : Lˣ :=
  Units.map toLaurent.toMonoidHom u *
    Units.map invert.toMonoidHom (Units.map toLaurent.toMonoidHom v)

theorem product_val (u v : R[X]ˣ) :
    (product u v).val = u.val.toLaurent * invert v.val.toLaurent := rfl

theorem product_mul (u v a b : R[X]ˣ) :
    product (u*a) (v*b) = product u v * product a b := by
  rw [product, product, product, map_mul, map_mul, map_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem Near.mul {u v : R[X]ˣ} (h : Near I u) (k : Near I v) : Near I (u*v) := by
  rw [Near, Units.val_mul, map_mul]
  exact Small.combine h k

theorem near_one : Near I 1 := by
  rw [Near, Units.val_one, map_one, sub_self]
  exact small_zero

theorem separate {x : L} (h : Small I x) :
    ∃ p q : R[X], Small I p.toLaurent ∧ Small I q.toLaurent ∧
      x = p.toLaurent + invert q.toLaurent := by
  let a := lift₀ R x
  obtain ⟨hd, ha⟩ : delta R a = x ∧ anchor R a = 0 := split₀ R x
  refine ⟨-a.1,a.2,small_chart ?_,small_chart ?_,?_⟩
  · intro n
    rw [coeff_neg]
    cases n with
    | zero =>
      change -anchor R a ∈ I
      rw [ha, neg_zero]
      exact I.zero_mem
    | succ n =>
      rw [← delta_pos R a n, hd]
      exact h _
  · intro n
    cases n with
    | zero =>
      have e := h 0
      rw [← hd, delta_zero] at e
      change a.1.coeff 0 = 0 at ha
      rwa [ha, sub_zero] at e
    | succ n =>
      rw [← delta_neg R a n, hd]
      exact h _
  · rw [← hd, delta_apply, map_neg, sub_eq_add_neg, add_comm]

theorem correction (e : IsNilpotent I) {d : ℕ} (hd : 0 < d) {x : L}
    (h : Small (I ^ d) (x - 1)) :
    ∃ a b : R[X]ˣ, Near I a ∧ Near I b ∧
      Small (I ^ (d+1)) (x * ((product a b)⁻¹).val - 1) := by
  obtain ⟨p,q,hp,hq,eq⟩ := separate h
  have p₁ := hp.weaken (Ideal.pow_le_self hd.ne')
  have q₁ := hq.weaken (Ideal.pow_le_self hd.ne')
  obtain ⟨a,ha⟩ := (chart_nil p₁ e).isUnit_one_add
  obtain ⟨b,hb⟩ := (chart_nil q₁ e).isUnit_one_add
  refine ⟨a,b,?_,?_,?_⟩
  · rwa [Near, ha, map_add, map_one, add_sub_cancel_left]
  · rwa [Near, hb, map_add, map_one, add_sub_cancel_left]
  · have t : x - (product a b).val = -(p.toLaurent * invert q.toLaurent) := by
      rw [product_val, ha, hb, map_add, map_add, map_add, map_one, map_one,
        ← sub_add_cancel x 1, eq]
      ring
    have u : x * ((product a b)⁻¹).val - 1 =
        (p.toLaurent * invert q.toLaurent) * (-((product a b)⁻¹).val) := by
      rw [mul_neg, ← neg_mul, ← t, sub_mul, Units.mul_inv]
    rw [u, pow_succ]
    exact (hp.mul q₁.reflect).times _

end
end GLC1.ProjectiveLine.NilGauge
