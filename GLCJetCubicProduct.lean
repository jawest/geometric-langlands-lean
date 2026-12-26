import GLCJetOneStep

/-! Ordered multiplication through degree three. -/
namespace GLCJet.Cubic
open PolyCoordinates.Quadratic
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
variable {R m : Type*} [CommRing R] [Fintype m] [DecidableEq m]
local notation "M" => Matrix m m R

omit [DecidableEq m] in
theorem vanish (I : Ideal R) (hi : I^4 ≤ ⊥) {a b : ℕ} (h : 4 ≤ a+b)
    {U V : M} (hu : Order I a U) (hv : Order I b V) : U*V = 0 := by
  ext i j
  exact Ideal.mem_bot.mp (hi (Ideal.pow_le_pow_right h (order_mul I hu hv i j)))

theorem product (I : Ideal R) (hi : I^4 ≤ ⊥) (A B C D E F : M)
    (ha : Order I 1 A) (hb : Order I 2 B) (hc : Order I 3 C)
    (hd : Order I 1 D) (he : Order I 2 E) (hf : Order I 3 F) :
    (1+A+B+C)*(1+D+E+F) =
      1+A+B+C+D+E+F+A*D+A*E+B*D := by
  simp only [add_mul,mul_add,mul_one,one_mul,vanish I hi (by decide : 4 ≤ 1+3) ha hf,
    vanish I hi (by decide : 4 ≤ 2+2) hb he,vanish I hi (by decide : 4 ≤ 2+3) hb hf,
    vanish I hi (by decide : 4 ≤ 3+1) hc hd,vanish I hi (by decide : 4 ≤ 3+2) hc he,
    vanish I hi (by decide : 4 ≤ 3+3) hc hf,add_zero]
  abel

omit [Fintype m] [DecidableEq m] in
theorem pos (I : Ideal R) {a : R} {n : ℕ} (ha : a ∈ I^n) (U : M) :
    Order I n (a • U) :=
  fun _ _ => Ideal.mul_mem_right _ _ ha

omit [Fintype m] [DecidableEq m] in
theorem plus (I : Ideal R) {n : ℕ} {U V : M} (h : Order I n U) (g : Order I n V) :
    Order I n (U+V) := fun i j => add_mem (h i j) (g i j)

def jet (s : R) (U Q C : M) := OneStep.jet s U Q + s^3 • C

theorem unit (I : Ideal R) (hi : I^4 ≤ ⊥) {s : R} (hs : s ∈ I) (U Q C : M) :
    IsUnit (jet s U Q C) := by
  let N := s • U + s^2 • Q + s^3 • C
  have h : Order I 1 N := plus I (plus I (pos I (by rwa [pow_one]) U)
    (pos I (by rw [pow_one];exact Ideal.pow_mem_of_mem I hs 2 (by decide)) Q))
    (pos I (by rw [pow_one];exact Ideal.pow_mem_of_mem I hs 3 (by decide)) C)
  have z : N*N*N*N = 0 :=
    vanish I hi (by decide : 4 ≤ ((1+1)+1)+1) (order_mul I (order_mul I h h) h) h
  rw [jet,OneStep.jet,add_assoc 1,add_assoc 1]
  change IsUnit (1+N)
  refine ⟨⟨1+N,1-N+N*N-N*N*N,?_,?_⟩,rfl⟩
  · calc
      _ = 1-N*N*N*N := by noncomm_ring
      _ = 1 := by rw [z,sub_zero]
  · calc
      _ = 1-N*N*N*N := by noncomm_ring
      _ = 1 := by rw [z,sub_zero]

theorem combine (s t : R) (U Q C D E F : M)
    (hq : Q+Q = D+U*U)
    (h21 : C+C+C = E+U*D+Q*U)
    (h12 : C+C+C = F+U*Q) :
    1 + s • U + s^2 • Q + s^3 • C + t • U + (s*t) • D + t^2 • Q +
      (s^2*t) • E + (s*t^2) • F + t^3 • C +
      (s*t) • (U*U) + (s^2*t) • (U*D) + (s*t^2) • (U*Q) + (s^2*t) • (Q*U) =
    jet (s+t) U Q C := by
  have quad : (s+t)^2 • Q = s^2 • Q + t^2 • Q + (s*t) • (D+U*U) := by
    rw [← hq,show (s+t)^2 = s^2 + t^2 + (s*t+s*t) by ring,add_smul,add_smul,add_smul,smul_add]
  have cub : (s+t)^3 • C = s^3 • C + t^3 • C + (s^2*t) • (E+U*D+Q*U) +
      (s*t^2) • (F+U*Q) := by
    rw [← h21,← h12,show (s+t)^3 =
      s^3+t^3+(s^2*t+s^2*t+s^2*t)+(s*t^2+s*t^2+s*t^2) by ring]
    simp only [add_smul,smul_add]
  rw [jet,OneStep.jet,quad,cub,add_smul]
  simp only [smul_add]
  abel

end
end GLCJet.Cubic
