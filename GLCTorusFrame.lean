import GLCProjectiveLineForms

/-! # The logarithmic Kähler frame in arbitrary finite arity

Graded Euler derivations are dual to dlog of the coordinate characters.
The proof works in every characteristic, including arity zero.
-/

open KaehlerDifferential

set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {n : ℕ}

abbrev W (n : ℕ) := Fin n → ℤ
abbrev R (n : ℕ) := AddMonoidAlgebra k (W n)

def axis (i : Fin n) : W n := Pi.single i 1

theorem decompose (w : W n) : ∑ i, w i • axis i = w := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [axis]
  · intro i _ hi
    simp [axis, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

def χ (w : W n) : R k n := Finsupp.single w 1

theorem χ_add (v w : W n) : χ k (v + w) = χ k v * χ k w := by
  unfold χ
  rw [AddMonoidAlgebra.single_mul_single, one_mul]

theorem χ_zero : χ k (0 : W n) = 1 := rfl

/-- dlog of a Laurent character. -/
def logWeight : (W n) →+ Ω[R k n⁄k] where
  toFun w := χ k (-w) • D k (R k n) (χ k w)
  map_zero' := by rw [χ_zero, Derivation.map_one_eq_zero, smul_zero]
  map_add' v w := by
    rw [χ_add k v, Derivation.leibniz, smul_add, smul_smul, smul_smul,
      ← χ_add, ← χ_add, show -(v + w) + v = -w by abel,
      show -(v + w) + w = -v by abel, add_comm]

theorem logWeight_apply (w : W n) :
    logWeight k w = χ k (-w) • D k (R k n) (χ k w) := rfl

/-- Rescale the coefficients without changing the weight. -/
def scale (c : W n → k) : R k n →ₗ[k] R k n :=
  Finsupp.linearCombination k (fun w => c w • χ k w)

theorem scale_χ (c : W n → k) (w : W n) :
    scale k c (χ k w) = c w • χ k w := by
  exact (Finsupp.linearCombination_single k (v := fun v => c v • χ k v) 1 w).trans (one_smul _ _)

theorem scale_coeff (c : W n → k) (f : R k n) (w : W n) :
    scale k c f w = c w * f w := by
  induction f using AddMonoidAlgebra.induction_on with
  | hM v =>
    change scale k c (χ k v) w = c w * χ k v w
    rw [scale_χ, Finsupp.smul_apply, smul_eq_mul, χ, Finsupp.single_apply]
    split <;> simp_all
  | hadd f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | hsmul a f hf =>
    rw [map_smul, Finsupp.smul_apply, hf, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

/-- A signed integral weight functional gives an Euler derivation. -/
def euler (p : (W n) →+ ℤ) : Derivation k (R k n) (R k n) :=
  Derivation.mk' (scale k fun w => (p w : k)) (by
    intro f g
    simp only [smul_eq_mul]
    induction f using AddMonoidAlgebra.induction_on with
    | hadd f g hf hg => rw [add_mul, map_add, hf, hg, map_add, add_mul, mul_add]; abel
    | hsmul a f hf =>
      rw [smul_mul_assoc, map_smul, hf, smul_add, smul_mul_assoc, map_smul, mul_smul_comm]
    | hM v =>
      change scale k _ (χ k v * g) = χ k v * _ + g * scale k _ (χ k v)
      induction g using AddMonoidAlgebra.induction_on with
      | hadd f g hf hg => rw [mul_add, map_add, hf, hg, map_add, add_mul, mul_add]; abel
      | hsmul a f hf =>
        rw [mul_smul_comm, map_smul, hf, smul_add, map_smul, mul_smul_comm, smul_mul_assoc]
      | hM w =>
        change scale k _ (χ k v * χ k w) = χ k v * scale k _ (χ k w) + χ k w * _
        rw [← χ_add, scale_χ, scale_χ, scale_χ, map_add, Int.cast_add, add_smul,
          mul_smul_comm, mul_smul_comm, mul_comm (χ k w), ← χ_add, add_comm])

theorem euler_χ (p : (W n) →+ ℤ) (w : W n) :
    euler k p (χ k w) = (p w : k) • χ k w :=
  scale_χ k _ w

theorem euler_coeff (p : (W n) →+ ℤ) (f : R k n) (w : W n) :
    euler k p f w = (p w : k) * f w :=
  scale_coeff k (fun v => (p v : k)) f w


def proj (i : Fin n) : W n →+ ℤ := ⟨⟨fun w => w i, rfl⟩, fun _ _ => rfl⟩

def coords : Ω[R k n⁄k] →ₗ[R k n] (Fin n → R k n) :=
  LinearMap.pi fun i => (euler k (proj i)).liftKaehlerDifferential

theorem coords_D (f : R k n) (i : Fin n) :
    coords k (D k (R k n) f) i = euler k (proj i) f :=
  Derivation.liftKaehlerDifferential_comp_D _ _

theorem coords_log (w : W n) (i : Fin n) :
    coords k (logWeight k w) i = (w i : R k n) := by
  rw [logWeight_apply, map_smul, Pi.smul_apply, coords_D, euler_χ,
    smul_eq_mul, mul_smul_comm, ← χ_add, neg_add_cancel, χ_zero]
  simp [Algebra.smul_def, proj]

def assemble : (Fin n → R k n) →ₗ[R k n] Ω[R k n⁄k] where
  toFun x := ∑ i, x i • logWeight k (axis i)
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum, smul_smul]

theorem assemble_apply (x : Fin n → R k n) :
    assemble k x = ∑ i, x i • logWeight k (axis i) := rfl

theorem assemble_log (w : W n) : assemble k (coords k (logWeight k w)) = logWeight k w := by
  rw [assemble_apply]
  simp_rw [coords_log, Int.cast_smul_eq_zsmul, ← map_zsmul]
  rw [← map_sum, decompose]

theorem coords_assemble (x : Fin n → R k n) : coords k (assemble k x) = x := by
  funext j
  rw [assemble_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [coords_log, axis]
  · intro i _ hi
    simp [coords_log, axis, Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

theorem D_χ (w : W n) : D k (R k n) (χ k w) = χ k w • logWeight k w := by
  rw [logWeight_apply, smul_smul, ← χ_add, add_neg_cancel, χ_zero, one_smul]

def frame : Ω[R k n⁄k] ≃ₗ[R k n] (Fin n → R k n) :=
  LinearEquiv.ofLinear (coords k) (assemble k)
    (LinearMap.ext (coords_assemble k))
    (by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro f
      change assemble k (coords k (D k (R k n) f)) = D k (R k n) f
      induction f using AddMonoidAlgebra.induction_on with
      | hM w =>
        change assemble k (coords k (D k (R k n) (χ k w))) = D k (R k n) (χ k w)
        rw [D_χ, map_smul, map_smul, assemble_log]
      | hadd f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | hsmul a f hf =>
        rw [Derivation.map_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hf])

theorem expand (ω : Ω[R k n⁄k]) : ω = ∑ i, coords k ω i • logWeight k (axis i) :=
  ((frame k).symm_apply_apply ω).symm

end
end GLCTorusFrame
