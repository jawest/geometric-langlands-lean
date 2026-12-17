import GLCProjectiveNilFactor

/-! Uniqueness only needs that regular functions on both charts agreeing on the overlap are constant. No reducedness or field hypothesis is required. -/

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

theorem product_trivial {a b : R[X]ˣ} (ha : origin a = 1) (h : product a b = 1) :
    a = 1 ∧ b = 1 := by
  have t : a.val.toLaurent = invert (b⁻¹).val.toLaurent := by
    calc
      _ = (product a b).val * invert (b⁻¹).val.toLaurent := by
        rw [product_val, mul_assoc, ← map_mul, ← map_mul, Units.mul_inv,
          map_one, map_one, mul_one]
      _ = _ := by rw [h, Units.val_one, one_mul]
  have e : (a.val,(b⁻¹).val) = (1,1) := by
    apply detect R
    · rw [delta_apply, delta_apply]
      dsimp only
      rw [t, sub_self, map_one, map_one, sub_self]
    · change (origin a).val = (origin (1 : R[X]ˣ)).val
      rw [ha, map_one]
  exact ⟨Units.ext (congrArg Prod.fst e), inv_eq_one.mp (Units.ext (congrArg Prod.snd e))⟩

theorem product_injective {a b u v : R[X]ˣ} (ha : origin a = 1) (hu : origin u = 1)
    (h : product a b = product u v) : a = u ∧ b = v := by
  have e : product (a*u⁻¹) (b*v⁻¹) = 1 := by
    rw [product_mul, h, ← product_mul, mul_inv_cancel, mul_inv_cancel]
    simp only [product, map_one, one_mul]
  obtain ⟨s,t⟩ := product_trivial (by rw [map_mul, ha, map_inv, hu, inv_one, one_mul]) e
  exact ⟨mul_inv_eq_one.mp s,mul_inv_eq_one.mp t⟩

theorem Displays.absorb {x : L} {a b : R[X]ˣ} {c : Rˣ} (h : Displays x a b c) :
    x = (product a (b * const c)).val := by
  rw [h.2.2]
  simpa only [map_one, mul_one, one_mul] using (move_const a b 1 c).symm

theorem Displays.unique {x : L} {a b u v : R[X]ˣ} {c d : Rˣ}
    (h : Displays x a b c) (g : Displays x u v d) : a = u ∧ b = v ∧ c = d := by
  obtain ⟨e,f⟩ := product_injective h.1 g.1 (Units.ext (h.absorb.symm.trans g.absorb))
  have t := congrArg origin f
  rw [map_mul, map_mul, origin_const, origin_const, h.2.1, g.2.1, one_mul, one_mul] at t
  rw [t] at f
  exact ⟨e,mul_right_cancel f,t⟩

theorem unique_factorization {I : Ideal R} (e : IsNilpotent I) {x : L} (h : Small I (x - 1)) :
    ∃! f : R[X]ˣ × R[X]ˣ × Rˣ, Displays x f.1 f.2.1 f.2.2 := by
  obtain ⟨a,b,c,d,_⟩ := factor e h
  refine ⟨(a,b,c),d,?_⟩
  rintro ⟨u,v,w⟩ t
  obtain ⟨s,r,j⟩ := Displays.unique t d
  exact Prod.ext s (Prod.ext r j)

end
end GLC1.ProjectiveLine.NilGauge
