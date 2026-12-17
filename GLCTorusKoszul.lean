import GLCTorusFrame
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! # Signed Koszul differential in the logarithmic frame

For each character, wedge on the left by its integral weight. Mathlib's
left Clifford contraction at the zero quadratic form is interior product.
Its signed recursion lowers exterior degree and gives a homotopy at every
nonzero weight in characteristic zero. The contracting coordinate is chosen
separately at each weight.
-/

open ExteriorAlgebra
set_option warningAsError true
set_option maxHeartbeats 600000

namespace GLCTorusFrame
noncomputable section
universe u
variable (k : Type u) [Field k] {n p : ℕ}

abbrev E (n : ℕ) := ExteriorAlgebra k (Fin n → k)

def symbol (w : W n) : Fin n → k := fun i => w i

def wedgeD (w : W n) : E k n →ₗ[k] E k n :=
  LinearMap.mulLeft k (ι k (symbol k w))

theorem wedgeD_apply (w : W n) (x : E k n) :
    wedgeD k w x = ι k (symbol k w) * x := rfl

theorem wedgeD_sq (w : W n) (x : E k n) : wedgeD k w (wedgeD k w x) = 0 := by
  rw [wedgeD_apply, wedgeD_apply, ← mul_assoc, ι_sq_zero, zero_mul]

theorem wedgeD_zero (x : E k n) : wedgeD k 0 x = 0 := by
  rw [wedgeD_apply, show symbol k (0 : W n) = 0 by ext; simp [symbol], map_zero, zero_mul]

theorem left_grade (v : Fin n → k) {x : E k n} (hx : x ∈ ⋀[k]^p (Fin n → k)) :
    ι k v * x ∈ ⋀[k]^(p+1) (Fin n → k) := by
  rw [exteriorPower, pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) hx

def interior (l : Module.Dual k (Fin n → k)) : E k n →ₗ[k] E k n :=
  CliffordAlgebra.contractLeft (Q := 0) l

theorem interior_sign (l : Module.Dual k (Fin n → k)) (v : Fin n → k) (x : E k n) :
    interior k l (ι k v * x) = l v • x - ι k v * interior k l x :=
  CliffordAlgebra.contractLeft_ι_mul l v x

theorem interior_grade (l : Module.Dual k (Fin n → k)) {x : E k n}
    (hx : x ∈ ⋀[k]^p (Fin n → k)) :
    interior k l x ∈ ⋀[k]^p.pred (Fin n → k) ∧ (p = 0 → interior k l x = 0) := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    have h : interior k l (algebraMap k (E k n) r) = 0 :=
      CliffordAlgebra.contractLeft_algebraMap 0 l r
    exact ⟨h.symm ▸ Submodule.zero_mem _, fun _ => h⟩
  | add x y p hx hy ix iy =>
    rw [map_add]
    exact ⟨Submodule.add_mem _ ix.1 iy.1, fun hp => by rw [ix.2 hp, iy.2 hp, add_zero]⟩
  | mem_mul m hm p x hx ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [interior_sign, Nat.pred_succ]
    refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ hx) ?_, by simp⟩
    cases p with
    | zero => rw [ih.2 rfl, mul_zero]; exact Submodule.zero_mem _
    | succ p => exact left_grade k v ih.1

section
variable [CharZero k]

def dualWeight (w : W n) : Module.Dual k (Fin n → k) := by
  classical
  exact if h : ∃ i, w i ≠ 0 then
    (w h.choose : k)⁻¹ • LinearMap.proj h.choose else 0

theorem dualWeight_eval (w : W n) (hw : w ≠ 0) : dualWeight k w (symbol k w) = 1 := by
  have h : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  rw [dualWeight, dif_pos h, LinearMap.smul_apply]
  exact inv_mul_cancel₀ (Int.cast_ne_zero.mpr h.choose_spec)

theorem contraction (w : W n) (hw : w ≠ 0) (x : E k n) :
    interior k (dualWeight k w) (wedgeD k w x) +
      wedgeD k w (interior k (dualWeight k w) x) = x := by
  rw [wedgeD_apply, wedgeD_apply, interior_sign, dualWeight_eval k w hw, one_smul, sub_add_cancel]

end
end
end GLCTorusFrame
