import GLCJetFiniteTaylorHom

open Finset Function GLCJet.DividedPower
namespace GLCJet.OrdinaryTransport
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 190000

theorem divided_generator (k l : Fin 2) (n : ℕ) :
    iterate (MvPolynomial.pderiv k) n (MvPolynomial.X l : B) =
      if n=0 then MvPolynomial.X l else if n=1 ∧ k=l then 1 else 0 := by
  cases n with
  | zero => simp [GLCJet.DividedPower.iterate_zero]
  | succ n =>
    cases n with
    | zero =>
      have hw : weight 1 = 1 := by norm_num [weight, Nat.factorial]
      by_cases h : k=l <;> simp [GLCJet.DividedPower.iterate, hw, Function.iterate_one,
        MvPolynomial.pderiv_X, Pi.single_apply, h, Ne.symm]
    | succ n =>
      simp only [GLCJet.DividedPower.iterate, Function.iterate_succ_apply,
        MvPolynomial.pderiv_X]
      have hz : ∀ j : ℕ, ((MvPolynomial.pderiv k : B → B)^[j]) 0 = 0 := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
      by_cases h : k=l
      · subst l
        simp [Pi.single_apply, Function.iterate_succ_apply, Derivation.map_one_eq_zero, hz]
      · simp [Pi.single_apply, h, Ne.symm, hz]

end
end GLCJet.OrdinaryTransport

namespace GLCJet.OrdinaryTransport
open Finset Function GLCJet.DividedPower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000

variable {R : Type*} [CommRing R]

theorem finiteSeries_delta_at (N : ℕ) (x a : R) (d : ℕ) (hd : d < N) :
    finiteSeries N x (fun i => if i=d then a else 0) = a*x^d := by
  simp only [finiteSeries, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range,
    hd, if_true]

theorem finiteSeries_add (N : ℕ) (x : R) (f g : ℕ → R) :
    finiteSeries N x (fun i => f i + g i) = finiteSeries N x f + finiteSeries N x g := by
  simp only [finiteSeries, add_mul, Finset.sum_add_distrib]

theorem finiteTaylor_X0 (N : ℕ) (hN : 1 < N) (x y : R) (hx : x^N = 0)
    (hy : y^N = 0) (f : B →+* R) :
    finiteTaylor N (by omega) x y hx hy f (MvPolynomial.pderiv 0)
      (MvPolynomial.pderiv 1) (MvPolynomial.X 0) = f (MvPolynomial.X 0) + x := by
  change rectangular N x y (fun i j =>
    f (mixed (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) i j (MvPolynomial.X 0))) = _
  have H (i j : ℕ) : f (mixed (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) i j
      (MvPolynomial.X 0 : B)) =
      if j=0 then (if i=0 then f (MvPolynomial.X 0) else 0) +
        (if i=1 then 1 else 0) else 0 := by
    by_cases hj : j=0
    · subst j
      by_cases hi : i=0 <;> by_cases h₁ : i=1 <;>
        simp [mixed, divided_generator, hi, h₁]
    · simp [mixed, divided_generator, hj, divided_zero]
  simp_rw [H]
  unfold rectangular
  have h (j : ℕ) : finiteSeries N x (fun i => if j=0 then
      (if i=0 then f (MvPolynomial.X 0) else 0) + (if i=1 then 1 else 0) else 0) =
      if j=0 then f (MvPolynomial.X 0) + x else 0 := by
    by_cases hj : j=0
    · simp only [hj, if_true]
      rw [finiteSeries_add, finiteSeries_delta N x _ (by omega),
        finiteSeries_delta_at N x 1 1 hN, pow_one, one_mul]
    · simp [hj, finiteSeries]
  simp_rw [h]
  exact finiteSeries_delta N y _ (by omega)

end
end GLCJet.OrdinaryTransport

namespace GLCJet.OrdinaryTransport
open Finset Function GLCJet.DividedPower
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

variable {R : Type*} [CommRing R]

theorem finiteTaylor_X1 (N : ℕ) (hN : 1 < N) (x y : R) (hx : x^N = 0)
    (hy : y^N = 0) (f : B →+* R) :
    finiteTaylor N (by omega) x y hx hy f (MvPolynomial.pderiv 0)
      (MvPolynomial.pderiv 1) (MvPolynomial.X 1) = f (MvPolynomial.X 1) + y := by
  change rectangular N x y (fun i j =>
    f (mixed (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) i j (MvPolynomial.X 1))) = _
  have H (i j : ℕ) : f (mixed (MvPolynomial.pderiv 0) (MvPolynomial.pderiv 1) i j
      (MvPolynomial.X 1 : B)) =
      if i=0 then (if j=0 then f (MvPolynomial.X 1) else 0) +
        (if j=1 then 1 else 0) else 0 := by
    by_cases h : j=0
    · subst j; by_cases hi : i=0 <;> simp [mixed, divided_generator, hi]
    by_cases h₁ : j=1
    · subst j
      cases i with
      | zero => simp [mixed, divided_generator, GLCJet.DividedPower.iterate_zero]
      | succ i => simp [mixed, divided_generator, divided_one_succ]
    · simp [mixed, divided_generator, h, h₁, divided_zero]
  simp_rw [H]
  unfold rectangular
  simp_rw [finiteSeries_delta N x _ (by omega)]
  rw [finiteSeries_add, finiteSeries_delta N y _ (by omega),
    finiteSeries_delta_at N y 1 1 hN, pow_one, one_mul]

end
end GLCJet.OrdinaryTransport
