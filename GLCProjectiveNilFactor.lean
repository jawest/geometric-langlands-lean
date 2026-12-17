import GLCProjectiveNilStep

/-! Induct on the remaining nilpotence bound, then remove both chart constants. All inverses are inverses of units in the polynomial rings. -/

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

/-- At most n more steps are needed at order d if I^(d+n) vanishes. -/
theorem lift (e : IsNilpotent I) (n : ℕ) {d : ℕ} (hd : 0 < d)
    (bound : I ^ (d+n) = 0) {x : L} (h : Small (I ^ d) (x - 1)) :
    ∃ a b : R[X]ˣ, Near I a ∧ Near I b ∧ x = (product a b).val := by
  induction n generalizing d x with
  | zero =>
    rw [Nat.add_zero] at bound
    rw [bound] at h
    refine ⟨1,1,near_one,near_one,?_⟩
    rw [sub_eq_zero.mp h.vanish, product_val, Units.val_one, map_one, map_one, one_mul]
  | succ n ih =>
    obtain ⟨a,b,ha,hb,ht⟩ := correction e hd h
    obtain ⟨u,v,hu,hv,eq⟩ := ih (d := d+1) (by omega)
      (by rwa [show d+1+n = d+n.succ by omega]) ht
    refine ⟨u*a,v*b,hu.mul ha,hv.mul hb,?_⟩
    rw [product_mul, Units.val_mul, ← eq, mul_assoc, Units.inv_mul, mul_one]

def origin : R[X]ˣ →* Rˣ := Units.map constantCoeff.toMonoidHom
def const : Rˣ →* R[X]ˣ := Units.map C.toMonoidHom
def normalized (a : R[X]ˣ) := a * const (origin a)⁻¹

theorem origin_val (a : R[X]ˣ) : (origin a).val = a.val.coeff 0 := rfl

theorem origin_const (c : Rˣ) : origin (const c) = c :=
  Units.ext (coeff_C_zero (a := c.val))

theorem origin_normalized (a : R[X]ˣ) : origin (normalized a) = 1 := by
  rw [normalized, map_mul, origin_const, mul_inv_cancel]

theorem Near.origin_mem {a : R[X]ˣ} (h : Near I a) : (origin a).val - 1 ∈ I := by
  have h₀ := h 0
  rw [Finsupp.sub_apply, ← Int.natCast_zero, nat_coeff] at h₀
  rw [origin_val]
  change _ - (Finsupp.single 0 (1 : R) : ℤ →₀ R) 0 ∈ I at h₀
  rwa [Finsupp.single_eq_same] at h₀

theorem near_const {c : Rˣ} (h : c.val - 1 ∈ I) : Near I (const c) := by
  change Small I ((C c.val).toLaurent - 1)
  rw [← map_one toLaurent, ← map_sub, ← map_one (C (R := R)), ← map_sub]
  apply small_chart
  intro n
  cases n with
  | zero => rwa [coeff_C_zero]
  | succ n => rw [coeff_C, if_neg (by omega)]; exact I.zero_mem

theorem Near.normalize {a : R[X]ˣ} (h : Near I a) : Near I (normalized a) := by
  refine h.mul (near_const ?_)
  rw [show ((origin a)⁻¹).val - 1 = ((origin a).val - 1) * (-((origin a)⁻¹).val) by
    rw [mul_neg, sub_mul, Units.mul_inv, one_mul, neg_sub]]
  exact I.mul_mem_right _ h.origin_mem

theorem move_const (a b : R[X]ˣ) (c d : Rˣ) :
    (product (a * const c) (b * const d)).val =
      (product a b).val * LaurentPolynomial.C (c*d).val := by
  rw [product_mul, Units.val_mul, product_val (const c)]
  change _ * ((C c.val).toLaurent * invert (C d.val).toLaurent) = _
  rw [toLaurent_C, toLaurent_C, LaurentPolynomial.invert_C, Units.val_mul, map_mul]

/-- The constant is the third factor. It need not be the original weight-zero coefficient. -/
def Displays (x : L) (a b : R[X]ˣ) (c : Rˣ) : Prop :=
  origin a = 1 ∧ origin b = 1 ∧ x = (product a b).val * LaurentPolynomial.C c.val

theorem factor (e : IsNilpotent I) {x : L} (h : Small I (x - 1)) :
    ∃ a b : R[X]ˣ, ∃ c : Rˣ, Displays x a b c ∧ Near I a ∧ Near I b ∧ c.val - 1 ∈ I := by
  obtain ⟨n,hn⟩ := e
  obtain ⟨a,b,ha,hb,eq⟩ := lift (I := I) ⟨n,hn⟩ n (d := 1) (by decide)
    (by rw [pow_add, hn, mul_zero]) (x := x) (by rwa [pow_one])
  refine ⟨normalized a, normalized b, origin a * origin b,
    ⟨origin_normalized _, origin_normalized _, ?_⟩, ha.normalize, hb.normalize, ?_⟩
  · rw [← move_const, normalized, normalized, mul_assoc, mul_assoc b, ← map_mul, ← map_mul,
      inv_mul_cancel, inv_mul_cancel, map_one, mul_one, mul_one, eq]
  · rw [Units.val_mul, show (origin a).val * (origin b).val - 1 =
        ((origin a).val - 1) * (origin b).val + ((origin b).val - 1) by ring]
    exact I.add_mem (I.mul_mem_right _ ha.origin_mem) hb.origin_mem

end
end GLC1.ProjectiveLine.NilGauge
