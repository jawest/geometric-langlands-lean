import GLCTriplePolynomialFaceMaps

open Algebra TensorProduct MvPolynomial GLCJet.SecondDiagonal
namespace GLCJet.TripleCoordinates
noncomputable section
universe u v w
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 175000
set_option synthInstance.maxSize 512
variable (k : Type u) [CommRing k] (σ : Type v)
variable {R : Type w} [CommRing R]
variable (f : A k σ →+* R) (steps : σ ⊕ σ → R)

def coordinateEval : D k σ →+* R := MvPolynomial.eval₂Hom f steps

theorem eval_ideal_le (I : Ideal R) (h : ∀ j, steps j ∈ I) :
    Ideal.map (coordinateEval k σ f steps) (variableIdeal k σ) ≤ I := by
  apply Ideal.map_le_iff_le_comap.mpr
  rw [variableIdeal, Ideal.span_le]
  rintro _ ⟨j,rfl⟩
  change coordinateEval k σ f steps (X j) ∈ I
  rw [coordinateEval, MvPolynomial.eval₂Hom_X']
  exact h j

theorem eval_power_zero (n : ℕ) (I : Ideal R) (h : ∀ j, steps j ∈ I) (hn : I^(n+1) ≤ ⊥)
    (z : D k σ) (hz : z ∈ variableIdeal k σ ^ (n+1)) :
    coordinateEval k σ f steps z = 0 := by
  apply Ideal.mem_bot.mp
  apply hn
  have hm := Ideal.mem_map_of_mem (coordinateEval k σ f steps) hz
  rw [Ideal.map_pow] at hm
  exact Ideal.pow_right_mono (eval_ideal_le k σ f steps I h) _ hm

def evalTruncated (n : ℕ) (I : Ideal R) (h : ∀ j, steps j ∈ I) (hn : I^(n+1) ≤ ⊥) :
    DJ k σ n →+* R :=
  Ideal.Quotient.lift _ (coordinateEval k σ f steps) (eval_power_zero k σ f steps n I h hn)

def evalActual (n : ℕ) (I : Ideal R) (h : ∀ j, steps j ∈ I) (hn : I^(n+1) ≤ ⊥) :
    TJ k σ n →+* R :=
  (evalTruncated k σ f steps n I h hn).comp (jetEquiv k σ n).toRingHom

variable (n : ℕ) (I : Ideal R) (h : ∀ j, steps j ∈ I) (hn : I^(n+1) ≤ ⊥)

theorem evalActual_repr (z : T k σ) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ z) =
      coordinateEval k σ f steps (coordinates k σ z) := rfl

theorem evalActual_point0 (a : A k σ) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (p0 k σ a)) = f a := by
  rw [evalActual_repr,eval_point0,coordinateEval,MvPolynomial.eval₂Hom_C]

theorem evalActual_point1X (i : σ) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (p1 k σ (X i))) =
      f (X i) + steps (Sum.inl i) := by
  rw [evalActual_repr,eval_point1,right1,MvPolynomial.aeval_X,map_add,
    coordinateEval,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X']

theorem evalActual_point2X (i : σ) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (p2 k σ (X i))) =
      f (X i) + steps (Sum.inl i) + steps (Sum.inr i) := by
  rw [evalActual_repr,eval_point2,right2,MvPolynomial.aeval_X,map_add,map_add,
    coordinateEval,MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',MvPolynomial.eval₂Hom_X']

theorem evalActual_step01 (i : σ) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (step01 k σ i)) =
      steps (Sum.inl i) := by
  rw [evalActual_repr,coord_step01,coordinateEval,MvPolynomial.eval₂Hom_X']

theorem evalActual_step12 (i : σ) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (step12 k σ i)) =
      steps (Sum.inr i) := by
  rw [evalActual_repr,coord_step12,coordinateEval,MvPolynomial.eval₂Hom_X']

theorem evalActual_point1C (r : k) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (p1 k σ (C r))) = f (C r) := by
  rw [evalActual_repr,eval_point1,right1,MvPolynomial.aeval_C]
  exact MvPolynomial.eval₂Hom_C f steps (C r)

theorem evalActual_point2C (r : k) :
    evalActual k σ f steps n I h hn (Ideal.Quotient.mk _ (p2 k σ (C r))) = f (C r) := by
  rw [evalActual_repr,eval_point2,right2,MvPolynomial.aeval_C]
  exact MvPolynomial.eval₂Hom_C f steps (C r)

end
end GLCJet.TripleCoordinates
