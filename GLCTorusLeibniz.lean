import GLCTorusMix
import GLCTorusPointD

/-! # Total Leibniz rule by finite additivity -/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits
open AlgebraicTopology Opposite Simplicial
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace GLCTorusAW
noncomputable section
universe u
open GLCTorusFrame GLCTorusTotal GLCFoundations
variable (k : Type u) [Field k] {m n p q r s t : ℕ}

theorem point_shift (h : p+r=n) (e : q+s=t) (x : Piece k p q) (y : Piece k r s) :
    point (X := U k) n t (wedge k h e x y) = pair k p q r s x y := by
  subst n; subst t; rfl

theorem D_pair (x : Piece k p q) (y : Piece k r s) :
    D (U k) (pair k p q r s x y) =
      (pair k (p+1) q r s (Hdiff k x) y + pair k p (q+1) r s (Vdiff k x) y) +
      (-1:ℤ)^(p+q) • (pair k p q (r+1) s x (Hdiff k y) + pair k p q r (s+1) x (Vdiff k y)) := by
  conv_lhs => rw [pair, D_point, horizontal, vertical, point_add, point_add, point_sign,
    point_sign, point_shift, point_shift, point_shift, point_shift]
  rw [smul_add, add_add_add_comm]

theorem D_mix_point (a : p+q=m) (b : r+s=n) (x : Piece k p q) (y : Piece k r s) :
    D (U k) (mix k m n (point p q x) (point r s y)) =
      mix k (m+1) n (D (U k) (point p q x)) (point r s y) +
      (-1:ℤ)^m • mix k m (n+1) (point p q x) (D (U k) (point r s y)) := by
  rw [mix_point k a b, D_pair, D_point, D_point, mix_add, mix_add_right,
    mix_point k (AlexanderWhitney.left a) b, mix_point k (AlexanderWhitney.right a) b,
    mix_point k a (AlexanderWhitney.left b), mix_point k a (AlexanderWhitney.right b), a]

theorem D_mix {x y : Raw k} (hx : On m x) (hy : On n y) :
    D (U k) (mix k m n x y) = mix k (m+1) n (D (U k) x) y +
      (-1:ℤ)^m • mix k m (n+1) x (D (U k) y) := by
  refine on_induct (fun v => D (U k) (mix k m n v y) = mix k (m+1) n (D (U k) v) y +
    (-1:ℤ)^m • mix k m (n+1) v (D (U k) y)) ?_ ?_ ?_ hx
  · dsimp only; rw [mix_zero, map_zero, mix_zero, mix_zero, smul_zero, zero_add]
  · intro x z h g
    rw [mix_add, map_add, h, g, map_add, mix_add, mix_add, smul_add, add_add_add_comm]
  · intro p q a x
    let z := point (X := U k) p q x
    refine on_induct (fun w => D (U k) (mix k m n z w) = mix k (m+1) n (D (U k) z) w +
      (-1:ℤ)^m • mix k m (n+1) z (D (U k) w)) ?_ ?_ ?_ hy
    · dsimp only; rw [mix_zero_right, map_zero, mix_zero_right, mix_zero_right, smul_zero, zero_add]
    · intro y b h g
      rw [mix_add_right, map_add, h, g, map_add, mix_add_right, mix_add_right, smul_add, add_add_add_comm]
    · intro r s b y; exact D_mix_point k a b x y

end
end GLCTorusAW
