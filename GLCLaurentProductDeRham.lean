import GLCLaurentProductForms

/-!
# The Laurent de Rham complex in two variables

Use logarithmic coordinates for one-forms and orient two-forms by
dlog X₁ ∧ dlog X₂. On a nonzero weight choose the first invertible
exponent, with priority to the first coordinate. Only the inclusion
of invariant forms is asserted to be natural.
-/

open KaehlerDifferential

set_option warningAsError true
set_option maxHeartbeats 800000

namespace GLCLaurentProduct
noncomputable section
universe u
variable (k : Type u) [Field k]

local notation "Ω₁" => Ω[R k⁄k]
local notation "E₁" => euler k (AddMonoidHom.fst ℤ ℤ)
local notation "E₂" => euler k (AddMonoidHom.snd ℤ ℤ)

def left : Ω₁ →ₗ[k] R k :=
  ((LinearMap.fst (R k) (R k) (R k)).comp (coords k)).restrictScalars k

def right : Ω₁ →ₗ[k] R k :=
  ((LinearMap.snd (R k) (R k) (R k)).comp (coords k)).restrictScalars k

def curl : Ω₁ →ₗ[k] R k :=
  (E₁).toLinearMap.comp (right k) - (E₂).toLinearMap.comp (left k)

theorem curl_eq (ω : Ω₁) :
    curl k ω = E₁ (coords k ω).2 - E₂ (coords k ω).1 := rfl

theorem curl_D (f : R k) : curl k (D k (R k) f) = 0 := by
  rw [curl_eq, coords_D]
  apply Finsupp.ext
  intro w
  rw [Finsupp.sub_apply, euler_coeff, euler_coeff, euler_coeff, euler_coeff, Finsupp.zero_apply]
  ring

theorem curl_leibniz (f : R k) (ω : Ω₁) :
    curl k (f • ω) = wedge k (D k (R k) f) ω + f * curl k ω := by
  rw [curl_eq, curl_eq, map_smul, Prod.smul_mk, smul_eq_mul, smul_eq_mul,
    Derivation.leibniz, Derivation.leibniz, wedge, coords_D]
  simp only [smul_eq_mul]
  ring

theorem curl_exact (f g : R k) :
    curl k (f • D k (R k) g) = wedge k (D k (R k) f) (D k (R k) g) := by
  rw [curl_leibniz, curl_D, mul_zero, add_zero]

theorem curl_log (w : ℤ × ℤ) : curl k (logWeight k w) = 0 := by
  rw [curl_eq, coords_log]
  simp

/-- Inclusion in degree one of the weight-zero exterior subcomplex. -/
def invariant (a b : k) : Ω₁ :=
  a • logWeight k (1, 0) + b • logWeight k (0, 1)

theorem invariant_closed (a b : k) : curl k (invariant k a b) = 0 := by
  rw [invariant, map_add, map_smul, map_smul, curl_log, curl_log, smul_zero, smul_zero, add_zero]

theorem coords_invariant (a b : k) : coords k (invariant k a b) =
    (algebraMap k (R k) a, algebraMap k (R k) b) := by
  rw [invariant, map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower,
    coords_log, coords_log]
  simp [Prod.smul_mk, Algebra.smul_def]

def ix (w : ℤ × ℤ) : k := (w.1 : k)⁻¹
def iy (w : ℤ × ℤ) : k := if w.1 = 0 then (w.2 : k)⁻¹ else 0

/-- Interior multiplication in degree one. -/
def hOne : Ω₁ →ₗ[k] R k :=
  (scale k (ix k)).comp (left k) + (scale k (iy k)).comp (right k)

/-- ι_v(e₁ ∧ e₂) = v₁ e₂ − v₂ e₁. -/
def hTwo : R k →ₗ[k] Ω₁ :=
  ((assemble k).restrictScalars k).comp ((-scale k (iy k)).prod (scale k (ix k)))

theorem hOne_coeff (ω : Ω₁) (w : ℤ × ℤ) :
    hOne k ω w = ix k w * (coords k ω).1 w + iy k w * (coords k ω).2 w := by
  change (scale k (ix k) (coords k ω).1 + scale k (iy k) (coords k ω).2) w = _
  rw [Finsupp.add_apply, scale_coeff, scale_coeff]

theorem hTwo_coords (f : R k) :
    coords k (hTwo k f) = (-scale k (iy k) f, scale k (ix k) f) :=
  (frame k).apply_symm_apply _

theorem const_coeff (a : k) (w : ℤ × ℤ) :
    algebraMap k (R k) a w = if w = 0 then a else 0 := by
  change Finsupp.single (0 : ℤ × ℤ) a w = _
  rw [Finsupp.single_apply]
  by_cases h : w = 0
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h)]

private theorem coeffAdd (f g : R k) (w : ℤ × ℤ) :
    (f + g) w = f w + g w := rfl

private theorem coeffSub (f g : R k) (w : ℤ × ℤ) :
    (f - g) w = f w - g w := rfl

private theorem coeffNeg (f : R k) (w : ℤ × ℤ) : (-f) w = -f w := rfl


/-- Bilinearity for the alternating universal property. -/
def wedgeMap : Ω₁ →ₗ[R k] Ω₁ →ₗ[R k] R k :=
  LinearMap.mk₂ (R k) (wedge k)
    (by intros; simp only [wedge, map_add, Prod.fst_add, Prod.snd_add]; ring)
    (by intro c f g; rw [wedge, wedge, map_smul]; generalize coords k f = x; cases x; simp only [Prod.smul_mk, smul_eq_mul]; ring)
    (by intros; simp only [wedge, map_add, Prod.fst_add, Prod.snd_add]; ring)
    (by intro c f g; rw [wedge, wedge, map_smul]; generalize coords k g = x; cases x; simp only [Prod.smul_mk, smul_eq_mul]; ring)

theorem wedgeMap_apply (ω η : Ω₁) : wedgeMap k ω η = wedge k ω η := rfl

theorem wedge_invariant (a b c d : k) :
    wedge k (invariant k a b) (invariant k c d) = algebraMap k (R k) (a*d - b*c) := by
  rw [wedge, coords_invariant, coords_invariant, map_sub, map_mul, map_mul]

theorem exact_coeff (f : R k) :
    (coords k (D k (R k) f)).1 0 = 0 ∧ (coords k (D k (R k) f)).2 0 = 0 := by
  rw [coords_D]
  simp only [euler_coeff, map_zero, Int.cast_zero, zero_mul, and_self]

theorem curl_coeff (ω : Ω₁) : curl k ω 0 = 0 := by
  simp only [curl_eq, coeffSub, euler_coeff, map_zero, Int.cast_zero, zero_mul, sub_self]

variable [CharZero k]

theorem interior (w : ℤ × ℤ) (h : w ≠ 0) :
    ix k w * (w.1 : k) + iy k w * (w.2 : k) = 1 := by
  by_cases hx : w.1 = 0
  · have hy : w.2 ≠ 0 := fun hy => h (Prod.ext hx hy)
    simp [ix, iy, hx, hy]
  · simp [ix, iy, hx]

/-- The deformation identity in degree zero. -/
theorem retract_zero (f : R k) :
    hOne k (D k (R k) f) + algebraMap k (R k) (f 0) = f := by
  apply Finsupp.ext
  intro w
  rw [Finsupp.add_apply, hOne_coeff, coords_D, const_coeff]
  simp only [euler_coeff, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
  by_cases h : w = 0
  · simp [h]
  · rw [if_neg h, add_zero, ← mul_assoc, ← mul_assoc, ← add_mul, interior k w h, one_mul]

/-- The middle identity includes both off-diagonal cancellations. -/
theorem retract_one (ω : Ω₁) :
    D k (R k) (hOne k ω) + hTwo k (curl k ω) +
      invariant k ((coords k ω).1 0) ((coords k ω).2 0) = ω := by
  apply (frame k).injective
  change coords k _ = coords k ω
  rw [map_add, map_add, coords_D, hTwo_coords, coords_invariant, curl_eq]
  apply Prod.ext <;> apply Finsupp.ext <;> intro w <;>
    simp only [Prod.fst_add, Prod.snd_add, coeffAdd, coeffNeg, scale_coeff,
      euler_coeff, hOne_coeff, const_coeff, coeffSub, AddMonoidHom.coe_fst,
      AddMonoidHom.coe_snd] <;> by_cases h : w = 0
  · simp [h]
  · rw [if_neg h]
    calc
      _ = (ix k w * (w.1 : k) + iy k w * (w.2 : k)) * (coords k ω).1 w := by ring
      _ = _ := by rw [interior k w h, one_mul]
  · simp [h]
  · rw [if_neg h]
    calc
      _ = (ix k w * (w.1 : k) + iy k w * (w.2 : k)) * (coords k ω).2 w := by ring
      _ = _ := by rw [interior k w h, one_mul]

/-- In degree two the surviving constant multiplies dlog X₁ ∧ dlog X₂. -/
theorem retract_two (f : R k) :
    curl k (hTwo k f) + algebraMap k (R k) (f 0) = f := by
  apply Finsupp.ext
  intro w
  rw [Finsupp.add_apply, curl_eq, hTwo_coords, const_coeff]
  simp only [coeffSub, euler_coeff, scale_coeff, coeffNeg,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
  by_cases h : w = 0
  · simp [h]
  · rw [if_neg h]
    calc
      _ = (ix k w * (w.1 : k) + iy k w * (w.2 : k)) * f w := by ring
      _ = _ := by rw [interior k w h, one_mul]

theorem closed_iff (f : R k) :
    D k (R k) f = 0 ↔ f = algebraMap k (R k) (f 0) := by
  constructor
  · intro hf
    have h := retract_zero k f
    rw [hf, map_zero, zero_add] at h
    exact h.symm
  · intro hf
    conv_lhs => rw [hf]
    exact Derivation.map_algebraMap _ _

theorem exact_iff (ω : Ω₁) (hω : curl k ω = 0) :
    (∃ f, D k (R k) f = ω) ↔ (coords k ω).1 0 = 0 ∧ (coords k ω).2 0 = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact exact_coeff k f
  · rintro ⟨ha, hb⟩
    refine ⟨hOne k ω, ?_⟩
    have e := retract_one k ω
    rw [hω, map_zero, add_zero, ha, hb, invariant, zero_smul, zero_smul, add_zero, add_zero] at e
    exact e

theorem top_exact_iff (f : R k) : (∃ ω, curl k ω = f) ↔ f 0 = 0 := by
  constructor
  · rintro ⟨ω, rfl⟩
    exact curl_coeff k ω
  · intro hf
    refine ⟨hTwo k f, ?_⟩
    have e := retract_two k f
    rw [hf, map_zero, add_zero] at e
    exact e

end
end GLCLaurentProduct
