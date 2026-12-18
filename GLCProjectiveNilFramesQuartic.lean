import GLCProjectiveNilFramesLift
import GLCProjectiveCubicMixed

/-! Test over ℚ[ε]/(ε⁴). Both chart factors of the input are linear. Inverting the positive chart in a normalized trivialization forces a cubic term. -/

namespace GLC1.ProjectiveLine.NilFrames
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000
open Polynomial NilGauge
variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

namespace Quartic

abbrev D := AdjoinRoot (X ^ 4 : ℚ[X])
def ε : D := AdjoinRoot.root _

theorem fourth : ε ^ 4 = 0 := by
  change (AdjoinRoot.mk (X ^ 4 : ℚ[X]) X) ^ 4 = 0
  rw [← map_pow, AdjoinRoot.mk_self]

theorem third : ε ^ 3 ≠ 0 := by
  change (AdjoinRoot.mk (X ^ 4 : ℚ[X]) X) ^ 3 ≠ 0
  rw [← map_pow]
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X.pow 4) (pow_ne_zero 3 X_ne_zero)
    (by rw [natDegree_X_pow,natDegree_X_pow]; decide)

def m : D[X]ˣ :=
  (IsNilpotent.isUnit_one_add (show IsNilpotent (C ε * X) from
    ⟨4,by rw [mul_pow,← map_pow,fourth,map_zero,zero_mul]⟩)).unit

theorem val : m.val = 1 + C ε * X := rfl

theorem at_zero : origin m = 1 := by
  apply Units.ext
  rw [origin_val,val]
  simp

def mixed := product m m

theorem equation : mixed = product (m⁻¹)⁻¹ m := by rw [inv_inv]; rfl

theorem inverse : (m⁻¹).val = 1 - C ε * X + C (ε^2) * X^2 - C (ε^3) * X^3 := by
  have h : (C ε : D[X])^4 = 0 := by rw [← map_pow,fourth,map_zero]
  apply m.isUnit.mul_right_inj.mp
  rw [Units.mul_inv,val,map_pow,map_pow]
  linear_combination X^4 * h

theorem cubic_forced (a b : D[X]ˣ) (h : mixed = product a⁻¹ b) (o : origin a = 1) :
    a.val.coeff 3 = -(ε^3) ∧ a.val.coeff 3 ≠ 0 := by
  have eq := (gauge_unique (h.symm.trans equation) (by rw [o,map_inv,at_zero,inv_one])).1
  have e : a.val.coeff 3 = -(ε^3) := by
    rw [eq,inverse]
    simp [coeff_C,coeff_one,coeff_mul_X_pow,-map_pow]
  exact ⟨e,e.symm ▸ neg_ne_zero.mpr third⟩

def J : Ideal D := Ideal.span {ε}
def drop := Ideal.Quotient.mk J

theorem nil : IsNilpotent (RingHom.ker drop) := by
  refine ⟨4,?_⟩
  rw [drop,Ideal.mk_ker,J,Ideal.span_singleton_pow,fourth,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]

theorem congruent : overlap drop mixed = 1 := by
  have h : chart drop m = 1 := by
    apply Units.ext
    rw [chart_val,val,Polynomial.map_add,Polynomial.map_one,Polynomial.map_mul,Polynomial.map_C,
      show drop ε = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      map_zero,zero_mul,add_zero,Units.val_one]
  rw [mixed,overlap_product,h,product,map_one,map_one,one_mul]

theorem test :
    ∃! p : D[X]ˣ × D[X]ˣ, mixed = product p.1⁻¹ p.2 ∧
      chart drop p.1 = 1 ∧ chart drop p.2 = 1 ∧ origin p.1 = 1 ∧
      p.1.val.coeff 3 = -(ε^3) ∧ p.1.val.coeff 3 ≠ 0 := by
  obtain ⟨p,⟨e,x,y,o⟩,u⟩ := lift_one drop nil congruent
  exact ⟨p,⟨e,x,y,o,cubic_forced _ _ e o⟩,fun q h => u q ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩⟩

end Quartic

end
end GLC1.ProjectiveLine.NilFrames
