import GLCJetGrNormal

/-! Encode the two degrees as t-order and X-exponent. -/
namespace GLCJet.LineSlTwo.Gr
noncomputable section
universe u
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000
set_option maxRecDepth 2400

variable (k : Type u) [Field k]
local notation "R" => MvPolynomial (Fin 3) k
local notation "P" => Polynomial k
local notation "T" => Polynomial (Polynomial k)
local notation "e₀" => (MvPolynomial.X (0 : Fin 3) : R)
local notation "f₀" => (MvPolynomial.X (1 : Fin 3) : R)
local notation "h₀" => (MvPolynomial.X (2 : Fin 3) : R)

def cell (n i : ℕ) (c : k) : T := Polynomial.monomial n (Polynomial.monomial i c)

theorem cell_mul (n m i j : ℕ) (c d : k) :
    cell k n i c * cell k m j d = cell k (n+m) (i+j) (c*d) := by
  rw [cell,cell,Polynomial.monomial_mul_monomial,Polynomial.monomial_mul_monomial,cell]

theorem cell_pow (n i : ℕ) (c : k) (b : ℕ) :
    cell k n i c ^ b = cell k (n*b) (i*b) (c^b) := by
  rw [cell,Polynomial.monomial_pow,Polynomial.monomial_pow,cell]

def point : R →ₐ[k] T :=
  MvPolynomial.aeval fun i : Fin 3 =>
    if i = 0 then cell k 1 0 1 else if i = 1 then cell k 1 2 (-1) else cell k 1 1 (-2)

theorem point_e : point k e₀ = cell k 1 0 1 := by rw [point,MvPolynomial.aeval_X]; rfl
theorem point_f : point k f₀ = cell k 1 2 (-1) := by rw [point,MvPolynomial.aeval_X]; rfl
theorem point_h : point k h₀ = cell k 1 1 (-2) := by rw [point,MvPolynomial.aeval_X]; rfl

theorem point_quad : point k (quad k) = 0 := by
  have four : (4:T) = cell k 0 0 4 := by
    simp [cell,← Polynomial.C_mul_X_pow_eq_monomial,map_ofNat]
  rw [quad,map_add,map_mul,map_mul,map_pow,map_ofNat,point_h,point_e,point_f,four,
    cell_pow,cell_mul,cell_mul]
  norm_num [cell,← map_add]

def weight (b r : ℕ) : k := (-1 : k)^b * (-2 : k)^r

theorem point_normal (a b r : ℕ) :
    point k (normal k a b r) = cell k (a+b+r) (2*b+r) (weight k b r) := by
  simp only [normal,map_mul,map_pow,point_e,point_f,point_h,cell_pow,cell_mul,weight,
    zero_mul,one_mul,one_pow,zero_add]

variable [CharZero k]

theorem weight_ne (b r : ℕ) : weight k b r ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (pow_ne_zero _ (by norm_num))

/-- An explicit linear decoder. Its values outside i ≤ 2n play no role. -/
def decode : T →ₗ[k] R :=
  Polynomial.lsum fun n => Polynomial.lsum fun i =>
    LinearMap.toSpanSingleton k R
      ((weight k (i/2) (i%2))⁻¹ • normal k (n-i/2-i%2) (i/2) (i%2))

omit [CharZero k] in
theorem decode_cell (n i : ℕ) (c : k) :
    decode k (cell k n i c) =
      c • ((weight k (i/2) (i%2))⁻¹ • normal k (n-i/2-i%2) (i/2) (i%2)) := by
  simp only [decode,cell,Polynomial.lsum_apply]
  rw [Polynomial.sum_monomial_index _ _ (by simp),
    Polynomial.sum_monomial_index _ _ (by simp)]
  rfl

theorem decode_normal (a b r : ℕ) (hr : r ≤ 1) :
    decode k (point k (normal k a b r)) = normal k a b r := by
  rw [point_normal,decode_cell,show (2*b+r)/2 = b by omega,show (2*b+r)%2 = r by omega,
    show a+b+r-b-r = a by omega,smul_smul,mul_inv_cancel₀ (weight_ne k b r),one_smul]

end
end GLCJet.LineSlTwo.Gr
