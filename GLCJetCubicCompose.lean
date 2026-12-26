import GLCJetCubicProduct

namespace GLCJet.Cubic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
variable {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m R

theorem compose (I : Ideal R) (hi : I^4 ≤ ⊥) {s t : R} (hs : s ∈ I) (ht : t ∈ I)
    (U Q C V W N D E F : M)
    (hu : ∀ i j, V i j - U i j - s * D i j - s^2 * E i j ∈ I^3)
    (hw : ∀ i j, W i j - Q i j - s * F i j ∈ I^2)
    (hn : ∀ i j, N i j - C i j ∈ I)
    (hq : Q+Q = D+U*U)
    (h21 : C+C+C = E+U*D+Q*U)
    (h12 : C+C+C = F+U*Q) :
    jet s U Q C * jet t V W N = jet (s+t) U Q C := by
  have v : t • V = t • U + (s*t) • D + (s^2*t) • E := by
    ext i j
    have h : t * (V i j - U i j - s * D i j - s^2 * E i j) = 0 := by
      apply Ideal.mem_bot.mp
      exact hi (by rw [pow_succ' (n := 3)]; exact Ideal.mul_mem_mul ht (hu i j))
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    linear_combination h
  have w : t^2 • W = t^2 • Q + (s*t^2) • F := by
    ext i j
    have h : t^2 * (W i j - Q i j - s * F i j) = 0 := by
      apply Ideal.mem_bot.mp
      exact hi (by rw [show I^4 = I^2 * I^2 from pow_add I 2 2]
                   exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht 2) (hw i j))
    simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
    linear_combination h
  have n : t^3 • N = t^3 • C := by
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,← sub_eq_zero,← mul_sub]
    apply Ideal.mem_bot.mp
    exact hi (by rw [pow_succ (n := 3)];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow ht 3) (hn i j))
  have split : jet t V W N =
      1 + t • U + ((s*t) • D + t^2 • Q) +
        ((s^2*t) • E + (s*t^2) • F + t^3 • C) := by
    rw [jet,OneStep.jet,v,w,n]
    abel
  rw [split,jet,OneStep.jet,
    product I hi _ _ _ _ _ _
      (pos I (by rwa [pow_one]) U) (pos I (Ideal.pow_mem_pow hs 2) Q)
      (pos I (Ideal.pow_mem_pow hs 3) C) (pos I (by rwa [pow_one]) U)
      (plus I (pos I (by rw [sq];exact Ideal.mul_mem_mul hs ht) D)
        (pos I (Ideal.pow_mem_pow ht 2) Q))
      (plus I (plus I
        (pos I (by rw [pow_succ (n := 2)];exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hs 2) ht) E)
        (pos I (by rw [pow_succ' (n := 2)];exact Ideal.mul_mem_mul hs (Ideal.pow_mem_pow ht 2)) F))
        (pos I (Ideal.pow_mem_pow ht 3) C)), ← combine s t U Q C D E F hq h21 h12]
  simp only [mul_add, Matrix.smul_mul,Matrix.mul_smul,smul_smul,
    show s*(s*t) = s^2*t by ring]
  rw [mul_comm t s,show s*t*s = s^2*t by ring,mul_comm (t^2) s,mul_comm t (s^2)]
  abel
end
end GLCJet.Cubic
