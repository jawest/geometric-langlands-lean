import GLCLaurentProduct

/-!
# The two logarithmic coordinates on Kähler differentials

Euler derivations realize the inverse to the frame (dlog X₁, dlog X₂).
The determinant realizes the exterior square by its alternating universal property.
-/

open KaehlerDifferential

set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCLaurentProduct
noncomputable section
universe u
variable (k : Type u) [Field k]

/-- Rescale the coefficients without changing the weight. -/
def scale (c : ℤ × ℤ → k) : R k →ₗ[k] R k :=
  Finsupp.linearCombination k (fun w => c w • χ k w)

theorem scale_χ (c : ℤ × ℤ → k) (w : ℤ × ℤ) :
    scale k c (χ k w) = c w • χ k w := by
  exact (Finsupp.linearCombination_single k (v := fun v => c v • χ k v) 1 w).trans (one_smul _ _)

theorem scale_coeff (c : ℤ × ℤ → k) (f : R k) (w : ℤ × ℤ) :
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
def euler (p : (ℤ × ℤ) →+ ℤ) : Derivation k (R k) (R k) :=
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

theorem euler_χ (p : (ℤ × ℤ) →+ ℤ) (w : ℤ × ℤ) :
    euler k p (χ k w) = (p w : k) • χ k w :=
  scale_χ k _ w

theorem euler_coeff (p : (ℤ × ℤ) →+ ℤ) (f : R k) (w : ℤ × ℤ) :
    euler k p f w = (p w : k) * f w :=
  scale_coeff k (fun v => (p v : k)) f w

def coords : Ω[R k⁄k] →ₗ[R k] R k × R k :=
  (euler k (AddMonoidHom.fst ℤ ℤ)).liftKaehlerDifferential.prod
    (euler k (AddMonoidHom.snd ℤ ℤ)).liftKaehlerDifferential

theorem coords_D (f : R k) : coords k (D k (R k) f) =
    (euler k (AddMonoidHom.fst ℤ ℤ) f, euler k (AddMonoidHom.snd ℤ ℤ) f) := by
  rw [coords, LinearMap.prod_apply, Pi.prod, Derivation.liftKaehlerDifferential_comp_D,
    Derivation.liftKaehlerDifferential_comp_D]

theorem coords_log (w : ℤ × ℤ) :
    coords k (logWeight k w) = ((w.1 : R k), (w.2 : R k)) := by
  rw [logWeight_apply, map_smul, coords_D, euler_χ, euler_χ, Prod.smul_mk,
    smul_eq_mul, smul_eq_mul, mul_smul_comm, mul_smul_comm, ← χ_add, neg_add_cancel, χ_zero]
  simp [Algebra.smul_def]

def assemble : R k × R k →ₗ[R k] Ω[R k⁄k] :=
  (LinearMap.toSpanSingleton (R k) _ (logWeight k (1, 0))).coprod
    (LinearMap.toSpanSingleton (R k) _ (logWeight k (0, 1)))

theorem assemble_pair (a b : R k) :
    assemble k (a, b) = a • logWeight k (1, 0) + b • logWeight k (0, 1) := rfl

theorem assemble_log (w : ℤ × ℤ) : assemble k (coords k (logWeight k w)) = logWeight k w := by
  rw [coords_log, assemble_pair, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
    ← map_zsmul, ← map_zsmul, ← map_add]
  simp [Prod.smul_mk]

theorem D_χ (w : ℤ × ℤ) : D k (R k) (χ k w) = χ k w • logWeight k w := by
  rw [logWeight_apply, smul_smul, ← χ_add, add_neg_cancel, χ_zero, one_smul]

def frame : Ω[R k⁄k] ≃ₗ[R k] R k × R k :=
  LinearEquiv.ofLinear (coords k) (assemble k)
    (by
      apply LinearMap.ext
      rintro ⟨a, b⟩
      rw [LinearMap.comp_apply, assemble_pair, map_add, map_smul, map_smul,
        coords_log, coords_log]
      simp [Prod.smul_mk])
    (by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro f
      change assemble k (coords k (D k (R k) f)) = D k (R k) f
      induction f using AddMonoidAlgebra.induction_on with
      | hM w =>
        change assemble k (coords k (D k (R k) (χ k w))) = D k (R k) (χ k w)
        rw [D_χ, map_smul, map_smul, assemble_log]
      | hadd f g hf hg => rw [map_add, map_add, map_add, hf, hg]
      | hsmul a f hf =>
        rw [Derivation.map_smul, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hf])

theorem expand (ω : Ω[R k⁄k]) : ω =
    (coords k ω).1 • logWeight k (1, 0) + (coords k ω).2 • logWeight k (0, 1) :=
  ((frame k).symm_apply_apply ω).symm

def wedge (ω η : Ω[R k⁄k]) : R k :=
  (coords k ω).1 * (coords k η).2 - (coords k ω).2 * (coords k η).1

theorem wedge_basis : wedge k (logWeight k (1, 0)) (logWeight k (0, 1)) = 1 := by
  simp [wedge, coords_log]

theorem wedge_self (ω : Ω[R k⁄k]) : wedge k ω ω = 0 := by
  rw [wedge, mul_comm, sub_self]

/-- Every alternating bilinear map factors uniquely through our top form. -/
theorem wedge_universal {M : Type*} [AddCommGroup M] [Module (R k) M]
    (B : Ω[R k⁄k] →ₗ[R k] Ω[R k⁄k] →ₗ[R k] M) (h : ∀ ω, B ω ω = 0) :
    ∃! l : R k →ₗ[R k] M, ∀ ω η, l (wedge k ω η) = B ω η := by
  let x := logWeight k (1, 0)
  let y := logWeight k (0, 1)
  have hxy : B y x = -(B x y) := by
    have e := h (x + y)
    rw [map_add B, LinearMap.add_apply, map_add, map_add, h, h, zero_add, add_zero] at e
    exact eq_neg_of_add_eq_zero_right e
  refine ⟨LinearMap.toSpanSingleton _ _ (B x y), ?_, ?_⟩
  · intro ω η
    conv_rhs => rw [expand k ω, expand k η]
    change _ = B (_ • x + _ • y) (_ • x + _ • y)
    simp only [LinearMap.toSpanSingleton_apply, wedge, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, h, hxy, smul_zero, zero_add,
      add_zero, smul_neg, smul_smul, sub_smul, sub_eq_add_neg, neg_smul]
    rw [mul_comm (coords k η).1, mul_comm (coords k η).2, add_comm]
  · intro l hl
    have e := hl x y
    rw [show wedge k x y = 1 from wedge_basis k] at e
    apply LinearMap.ext
    intro t
    rw [LinearMap.toSpanSingleton_apply, ← e, ← map_smul, smul_eq_mul, mul_one]

end
end GLCLaurentProduct
