import GLCTripleRectangleSamples

open Algebra TensorProduct MvPolynomial TrivSqZeroExt
open GLCJet.TaylorSquare
namespace GLCJet.TripleCoordinates.Rectangle
noncomputable section
universe u v
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 175000
set_option synthInstance.maxSize 512
variable (k : Type u) [CommRing k] (σ : Type v) [DecidableEq σ]

theorem alongX_X (i l : σ) :
    alongX k σ i (X l) =
      origin k σ (X l) + (if l=i then Xstep (A₀ k σ) else 0) := by
  have d : MvPolynomial.pderiv i (X l : A₀ k σ) = if l=i then 1 else 0 := by
    rw [MvPolynomial.pderiv_X]; simp [Pi.single_apply,eq_comm]
  change (⟨⟨X l, MvPolynomial.pderiv i (X l)⟩,0⟩ : B k σ) = _
  rw [d]
  by_cases h : l=i
  · rw [if_pos h]
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [*,origin,Xstep,Ystep]
  · simp only [h,if_false,add_zero]
    rfl

theorem alongY_X (j l : σ) :
    alongY k σ j (X l) =
      origin k σ (X l) + (if l=j then Ystep (A₀ k σ) else 0) := by
  have d : MvPolynomial.pderiv j (X l : A₀ k σ) = if l=j then 1 else 0 := by
    rw [MvPolynomial.pderiv_X]; simp [Pi.single_apply,eq_comm]
  change (⟨⟨X l,0⟩,⟨MvPolynomial.pderiv j (X l),0⟩⟩ : B k σ) = _
  rw [d]
  by_cases h : l=j
  · rw [if_pos h]
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [*,origin,Xstep,Ystep]
  · simp only [h,if_false,add_zero]
    rfl

theorem both_X_step (i j l : σ) :
    both k σ i j (X l) = origin k σ (X l) +
      (if l=i then Xstep (A₀ k σ) else 0) + (if l=j then Ystep (A₀ k σ) else 0) := by
  rw [both_X]
  split_ifs <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp [*,origin,Xstep,Ystep]

omit [DecidableEq σ] in
theorem coeff (g : A₀ k σ →ₐ[k] B k σ) (r : k) :
    g (C r) = origin k σ (C r) := by
  rw [← MvPolynomial.algebraMap_eq, g.commutes, (origin k σ).commutes]

theorem forward_middle (i j : σ) (a : A₀ k σ) :
    forward k σ i j (Ideal.Quotient.mk _ (p1 k σ a)) = alongX k σ i a := by
  let p : A₀ k σ →+* TJ k σ 2 := (Ideal.Quotient.mk _).comp (p1 k σ).toRingHom
  have eq : (forward k σ i j).comp p = (alongX k σ i).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change forward k σ i j (Ideal.Quotient.mk _ (p1 k σ (C r))) = alongX k σ i (C r)
      unfold forward rectSample
      rw [evalActual_point1C, coeff]
      rfl
    · intro l
      change forward k σ i j (Ideal.Quotient.mk _ (p1 k σ (X l))) = alongX k σ i (X l)
      unfold forward rectSample
      rw [evalActual_point1X,alongX_X]
      rfl
  exact RingHom.congr_fun eq a

theorem reverse_middle (i j : σ) (a : A₀ k σ) :
    reverse k σ i j (Ideal.Quotient.mk _ (p1 k σ a)) = alongY k σ j a := by
  let p : A₀ k σ →+* TJ k σ 2 := (Ideal.Quotient.mk _).comp (p1 k σ).toRingHom
  have eq : (reverse k σ i j).comp p = (alongY k σ j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change reverse k σ i j (Ideal.Quotient.mk _ (p1 k σ (C r))) = alongY k σ j (C r)
      unfold reverse rectSample
      rw [evalActual_point1C, coeff]
      rfl
    · intro l
      change reverse k σ i j (Ideal.Quotient.mk _ (p1 k σ (X l))) = alongY k σ j (X l)
      unfold reverse rectSample
      rw [evalActual_point1X,alongY_X]
      rfl
  exact RingHom.congr_fun eq a

theorem forward_target (i j : σ) (a : A₀ k σ) :
    forward k σ i j (Ideal.Quotient.mk _ (p2 k σ a)) = both k σ i j a := by
  let p : A₀ k σ →+* TJ k σ 2 := (Ideal.Quotient.mk _).comp (p2 k σ).toRingHom
  have eq : (forward k σ i j).comp p = (both k σ i j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change forward k σ i j (Ideal.Quotient.mk _ (p2 k σ (C r))) = both k σ i j (C r)
      unfold forward rectSample
      rw [evalActual_point2C, coeff]
      rfl
    · intro l
      change forward k σ i j (Ideal.Quotient.mk _ (p2 k σ (X l))) = both k σ i j (X l)
      rw [forward_target_X,both_X_step]
  exact RingHom.congr_fun eq a

theorem reverse_target (i j : σ) (a : A₀ k σ) :
    reverse k σ i j (Ideal.Quotient.mk _ (p2 k σ a)) = both k σ i j a := by
  let p : A₀ k σ →+* TJ k σ 2 := (Ideal.Quotient.mk _).comp (p2 k σ).toRingHom
  have eq : (reverse k σ i j).comp p = (both k σ i j).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change reverse k σ i j (Ideal.Quotient.mk _ (p2 k σ (C r))) = both k σ i j (C r)
      unfold reverse rectSample
      rw [evalActual_point2C,coeff]
      rfl
    · intro l
      change reverse k σ i j (Ideal.Quotient.mk _ (p2 k σ (X l))) = both k σ i j (X l)
      rw [← forward_reverse_same_end_X,forward_target]
  exact RingHom.congr_fun eq a

end
end GLCJet.TripleCoordinates.Rectangle
