import GLCJetFiniteConvolution

open Finset Function GLCJet.DividedPower
namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2200000
variable {A R : Type*} [CommRing A] [Algebra ℚ A] [CommRing R]

theorem divided_zero (D : Derivation ℚ A A) (n : ℕ) : iterate D n 0 = 0 := by
  have h : ((D : A → A)^[n]) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  simp [GLCJet.DividedPower.iterate, h]

theorem divided_add (D : Derivation ℚ A A) (n : ℕ) (a b : A) :
    iterate D n (a+b) = iterate D n a + iterate D n b := by
  have h : ((D : A → A)^[n]) (a+b) = ((D : A → A)^[n]) a + ((D : A → A)^[n]) b := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]
  simp only [GLCJet.DividedPower.iterate, h, smul_add]

theorem divided_one_succ (D : Derivation ℚ A A) (n : ℕ) : iterate D (n+1) 1 = 0 := by
  rw [GLCJet.DividedPower.iterate, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  have h : ((D : A → A)^[n]) 0 = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]
  simp [h]

theorem finiteSeries_delta (N : ℕ) (x : R) (a : R) (hN : 0 < N) :
    finiteSeries N x (fun n => if n=0 then a else 0) = a := by
  unfold finiteSeries
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hN, if_true,
    pow_zero, mul_one]

/-- Finite ordered Taylor evaluation into a ring with nilpotent increments.
No commutation of the two original derivations is required for the map to
preserve products. -/
def finiteTaylor (N : ℕ) (hN : 0 < N) (x y : R) (hx : x^N = 0) (hy : y^N = 0)
    (f : A →+* R) (D E : Derivation ℚ A A) : A →+* R where
  toFun a := rectangular N x y (fun i j => f (mixed D E i j a))
  map_zero' := by
    simp [rectangular, finiteSeries, mixed, divided_zero]
  map_add' a b := by
    simp only [rectangular, finiteSeries, mixed, divided_add, map_add,
      add_mul, Finset.sum_add_distrib]
  map_mul' a b := by
    rw [rectangular_mul N x y hx hy]
    apply congrArg (rectangular N x y)
    funext i j
    rw [mixed_mul]
    simp only [map_sum,map_mul]
  map_one' := by
    have h (i j : ℕ) : f (mixed D E i j 1) =
        if j=0 then (if i=0 then 1 else 0) else 0 := by
      cases j <;> cases i <;> simp [mixed, GLCJet.DividedPower.iterate_zero,
        divided_zero, divided_one_succ]
    simp_rw [h]
    unfold rectangular
    have hz : finiteSeries N x (fun _ => (0:R)) = 0 := by simp [finiteSeries]
    have H (j : ℕ) : finiteSeries N x (fun i => if j=0 then
         (if i=0 then (1:R) else 0) else 0) = if j=0 then 1 else 0 := by
      by_cases hj : j=0
      · simp only [hj, if_true]; exact finiteSeries_delta N x 1 hN
      · simpa only [if_neg hj] using hz
    simp_rw [H]
    exact finiteSeries_delta N y 1 hN

end
end GLCJet.OrdinaryTransport
