import GLCTorusPoint

/-! # Horizontal and signed vertical differentials on single cells -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

theorem H_point (x : Piece k p q) :
    hor (U k) (point p q x) = point (p+1) q (Hdiff k x) := by
  funext i j
  cases i with
  | zero => rw [hor_zero, point_ne _ (Or.inl (by omega))]
  | succ i =>
    rw [hor_succ]
    by_cases h : p ≠ i ∨ q ≠ j
    · rw [point_ne _ h, map_zero, point_ne _ (by omega)]
    · push_neg at h; obtain ⟨rfl,rfl⟩ := h; rw [point_eq, point_eq]; rfl

theorem V_point (x : Piece k p q) :
    ver (U k) (point p q x) = point p (q+1) (Vdiff k x) := by
  funext i j
  cases j with
  | zero => rw [ver_zero, point_ne _ (Or.inr (by omega))]
  | succ j =>
    rw [ver_succ]
    by_cases h : p ≠ i ∨ q ≠ j
    · rw [point_ne _ h, map_zero, smul_zero, point_ne _ (by omega)]
    · push_neg at h
      obtain ⟨rfl,rfl⟩ := h
      rw [point_eq, point_eq]
      change (-1:k)^p • ((complex k p).d q (q+1)).hom x = _
      rw [complex_d, Vdiff, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg, Int.cast_one]
      rfl

theorem D_point (x : Piece k p q) :
    D (U k) (point p q x) = point (p+1) q (Hdiff k x) + point p (q+1) (Vdiff k x) := by
  rw [D, LinearMap.add_apply, H_point, V_point]

end
end GLCTorusAW
