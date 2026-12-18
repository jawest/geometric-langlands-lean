import GLCProjectiveCubicClassify
import GLCProjectiveWeightBase

/-! Polynomial units lift over any surjection with nilpotent kernel. Reduction commutes with both Laurent chart maps and with the signed potentials. -/

namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

def scalar : Rˣ →* Sˣ := Units.map φ.toMonoidHom
def chart : R[X]ˣ →* S[X]ˣ := Units.map (mapRingHom φ).toMonoidHom
def overlap : (LaurentPolynomial R)ˣ →* (LaurentPolynomial S)ˣ :=
  Units.map (Weight.laurent φ).toMonoidHom

theorem chart_val (a : R[X]ˣ) : (chart φ a).val = a.val.map φ := rfl

theorem chart_const (a : Rˣ) : chart φ (const a) = const (scalar φ a) :=
  Units.ext (Polynomial.map_C _)

theorem chart_origin (a : R[X]ˣ) : origin (chart φ a) = scalar φ (origin a) := by
  apply Units.ext
  rw [origin_val, chart_val, coeff_map]
  rfl

theorem overlap_product (a b : R[X]ˣ) :
    overlap φ (product a b) = product (chart φ a) (chart φ b) := by
  apply Units.ext
  change Weight.laurent φ (product a b).val = _
  rw [product_val, map_mul, Weight.change_invert, Weight.change_chart, Weight.change_chart]
  rfl

theorem chart_potentials (a b : R[X]ˣ) :
    ((potentials a b).1.map φ, (potentials a b).2.map φ) =
      potentials (chart φ a) (chart φ b) := by
  simp only [potentials, ← map_inv, chart_val, Polynomial.map_neg, Polynomial.map_mul,
    derivative_map]

theorem chart_surjective (surj : Function.Surjective φ)
    (nil : IsNilpotent (RingHom.ker φ)) : Function.Surjective (chart φ) := by
  intro a
  obtain ⟨p,hp⟩ := Polynomial.map_surjective φ surj a.val
  obtain ⟨q,hq⟩ := Polynomial.map_surjective φ surj (a⁻¹).val
  have m : (p*q-1).map φ = 0 := by
    rw [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_one,hp,hq,Units.mul_inv,sub_self]
  have h : IsNilpotent (p*q-1) := by
    refine chart_nil (small_chart ?_) nil
    intro n
    rw [RingHom.mem_ker, ← coeff_map, m, coeff_zero]
  have u : IsUnit (p*q) := by simpa using h.isUnit_add_one
  exact ⟨(isUnit_of_mul_isUnit_left u).unit, Units.ext hp⟩

theorem scalar_surjective (surj : Function.Surjective φ)
    (nil : IsNilpotent (RingHom.ker φ)) : Function.Surjective (scalar φ) := by
  intro c
  obtain ⟨a,h⟩ := chart_surjective φ surj nil (const c)
  exact ⟨origin a, by rw [← chart_origin, h, origin_const]⟩

theorem chart_one {a : R[X]ˣ} (h : Near (RingHom.ker φ) a) : chart φ a = 1 := by
  rw [Near, ← map_one (toLaurent (R := R)), ← map_sub] at h
  apply Units.ext
  rw [chart_val, Units.val_one, ← sub_eq_zero, ← Polynomial.map_one φ, ← Polynomial.map_sub]
  ext n
  rw [coeff_map,coeff_zero,← RingHom.mem_ker,← Weight.nat_coeff]
  exact h _

theorem small_of_one {x : (LaurentPolynomial R)ˣ} (h : overlap φ x = 1) :
    Small (RingHom.ker φ) (x.val - 1) := by
  have e : Weight.laurent φ x.val = 1 := congrArg Units.val h
  intro n
  rw [RingHom.mem_ker,← Weight.coeff_change,map_sub,e,map_one,sub_self]
  rfl

end
end GLC1.ProjectiveLine.NilFrames
