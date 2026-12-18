import GLCProjectiveNilFramesUnits

/-! Lift a prescribed reduced pair. The convention is e∞ = t e₀, so the chart multipliers satisfy t = u⁻¹v. The only extra choice is a lift of u(0). -/

namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

variable {t : (LaurentPolynomial R)ˣ} {a b : S[X]ˣ}

theorem gauge_unique {u v x y : R[X]ˣ} (h : product u⁻¹ v = product x⁻¹ y)
    (o : origin u = origin x) : u = x ∧ v = y := by
  have e : product (u⁻¹*x) (v*y⁻¹) = 1 := by
    rw [product_mul, h, ← product_mul, inv_mul_cancel, mul_inv_cancel]
    simp only [product,map_one,one_mul]
  obtain ⟨l,r⟩ := product_trivial (by rw [map_mul,map_inv,o,inv_mul_cancel]) e
  exact ⟨inv_mul_eq_one.mp l,mul_inv_eq_one.mp r⟩

/-- Arbitrary lifts of the polynomial units leave a discrepancy reducing to 1.
The finite induction in NilGauge.lift corrects precisely this discrepancy. -/
theorem lift_pair (surj : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))
    (h : overlap φ t = product a⁻¹ b) :
    ∃ u v : R[X]ˣ, t = product u⁻¹ v ∧ chart φ u = a ∧ chart φ v = b := by
  obtain ⟨x,hx⟩ := chart_surjective φ surj nil a
  obtain ⟨y,hy⟩ := chart_surjective φ surj nil b
  have e : overlap φ (t * (product x⁻¹ y)⁻¹) = 1 := by
    rw [map_mul,map_inv,overlap_product,map_inv,hx,hy,h,mul_inv_cancel]
  obtain ⟨u,v,_,hu,hv,f⟩ := Cubic.normalized_gauge nil (small_of_one φ e)
  exact ⟨u*x,v*y,by rw [mul_inv,product_mul,← f,inv_mul_cancel_right],
    by rw [map_mul,chart_one φ hu,one_mul,hx],by rw [map_mul,chart_one φ hv,one_mul,hy]⟩

theorem lift_framed (surj : Function.Surjective φ) (nil : IsNilpotent (RingHom.ker φ))
    (h : overlap φ t = product a⁻¹ b) (c : Rˣ) (hc : scalar φ c = origin a) :
    ∃! p : R[X]ˣ × R[X]ˣ, t = product p.1⁻¹ p.2 ∧
      chart φ p.1 = a ∧ chart φ p.2 = b ∧ origin p.1 = c := by
  obtain ⟨u,v,e,hu,hv⟩ := lift_pair φ surj nil h
  let d := (origin u)⁻¹ * c
  have hd : chart φ (const d) = 1 := by
    rw [chart_const,show scalar φ d = 1 by
      unfold d; rw [map_mul,map_inv,← chart_origin,hu,hc,inv_mul_cancel],map_one]
  have o : origin (u * const d) = c := by rw [map_mul,origin_const]; exact mul_inv_cancel_left _ _
  have l : t = product (u * const d)⁻¹ (v * const d) := e.trans (Cubic.constant_pair u v d).symm
  refine ⟨(u * const d,v * const d),⟨l,?_,?_,o⟩,?_⟩
  · change chart φ (u * const d) = a
    rw [map_mul,hd,mul_one,hu]
  · change chart φ (v * const d) = b
    rw [map_mul,hd,mul_one,hv]
  · rintro ⟨x,y⟩ ⟨g,_,_,i⟩
    obtain ⟨l',r'⟩ := gauge_unique (g.symm.trans l) (i.trans o.symm)
    exact Prod.ext l' r'

theorem lift_one (nil : IsNilpotent (RingHom.ker φ)) (h : overlap φ t = 1) :
    ∃! p : R[X]ˣ × R[X]ˣ, t = product p.1⁻¹ p.2 ∧
      chart φ p.1 = 1 ∧ chart φ p.2 = 1 ∧ origin p.1 = 1 := by
  obtain ⟨u,v,o,hu,hv,e⟩ := Cubic.normalized_gauge nil (small_of_one φ h)
  refine ⟨(u,v),⟨e,chart_one φ hu,chart_one φ hv,o⟩,?_⟩
  rintro ⟨x,y⟩ ⟨g,_,_,i⟩
  obtain ⟨l,r⟩ := gauge_unique (g.symm.trans e) (i.trans o.symm)
  exact Prod.ext l r

end
end GLC1.ProjectiveLine.NilFrames
